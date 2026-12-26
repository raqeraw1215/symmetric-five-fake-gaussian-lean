"""Verify the source manifest or build a portable ZIP with byte-level readback.

Run from the project or any other directory. A default build writes SHA256SUMS
in the project and SymmetricFive.zip next to the project directory. The --check
mode requires only Python and the extracted files. No compilation takes place.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "SHA256SUMS"
ARCHIVE = ROOT.parent / "SymmetricFive.zip"
ROOTS = [
    ".gitattributes", ".gitignore", "lean-toolchain", "lake-manifest.json", "lakefile.toml",
    "SymmetricFive.lean", "Audit.lean", "Certificates.lean", "README.md", "AXIOMS.md", "PRIOR_ART.md",
    "paper/main.tex", "paper/main.pdf", "paper/PROOF_AUDIT.md", "paper/PROOF_SKELETON.md",
    "research/CHECKS.md", "research/FOUR_TO_FIVE.md", "research/GITHUB.md", "research/NOTES.md",
    "research/arxiv.json", "research/catalog.json", "research/search.py", "scripts/windows-fonts.conf",
    "scripts/bundle.py", "scripts/check.py", "scripts/examples.py", "scripts/instance.py",
    "scripts/paper.py", "scripts/verify.py", "third_party/open-math-agents/README.md",
    "third_party/open-math-agents/LICENSE", "third_party/open-math-agents/NOTICE",
]
LOGS = ("axioms", "build", "check", "examples", "instances", "kernel", "latex", "pdf")


def ensure(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def digest(data):
    return sha256(data).hexdigest()


def text(data, name):
    return data[name].decode("utf-8")


def sources():
    files = ROOTS + [p.relative_to(ROOT).as_posix() for p in (ROOT / "SymmetricFive").glob("*.lean")]
    files += [f"logs/{name}.log" for name in LOGS]
    fresh = ROOT / "logs/fresh.log"
    if fresh.exists() and "Exit code 0" in fresh.read_text(encoding="utf-8"):
        files.append("logs/fresh.log")
    data = {name: (ROOT / name).read_bytes() for name in sorted(files)}
    ensure(len(data) == len(files), "Duplicate entry")
    return data


def check_evidence(data):
    build = text(data, "logs/build.log")
    ax = text(data, "logs/axioms.log")
    kernel = text(data, "logs/kernel.log")
    pdf = text(data, "logs/pdf.log")
    ensure("No project .olean files before build" in build, "Use a clean build")
    ensure("Build completed successfully" in build and "Exit code 0" in build, "Build failed")
    modules = {name[:-5].replace("/", ".") for name in data if name.endswith(".lean")}
    ensure(set(re.findall(r"^replaying (\S+)", kernel, re.M)) == modules, "Kernel module mismatch")
    ensure("Exit code 0" in kernel and "Replayed all" in kernel, "Kernel replay incomplete")
    reports = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", ax)
    expected = [n for src in ("Audit.lean", "Certificates.lean")
                for n in re.findall(r"^#print axioms (\S+)", text(data, src), re.M)]
    ensure(len(expected) == 31 and sorted(expected) == sorted(n for n, _ in reports),
           "Missing axiom report")
    for name, deps in reports:
        ensure(set(map(str.strip, deps.split(","))) <= {"propext", "Classical.choice", "Quot.sound"},
               "Unexpected dependency for " + name)
    ensure("Checked 31 dependency lists" in ax, "Unverified dependency log")
    for name, contents in data.items():
        if name.endswith(".lean") or name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            ensure(digest(contents) + " " + name in build, "Source changed since build " + name)
        if name in ("paper/main.pdf", "paper/main.tex"):
            ensure(digest(contents) + "  " + name in pdf, "Document changed since inspection " + name)
        if name.endswith(".md"):
            for link in re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", contents.decode("utf-8")):
                if link.startswith(("https://", "http://", "#")):
                    continue
                path = os.path.normpath(os.path.join(os.path.dirname(name), link.split("#")[0]))
                ref = Path(path).as_posix()
                ensure(ref in data or ref == "SHA256SUMS", f"Missing link {name} -> {ref}")
    ensure("PDF checks passed." in pdf and data["paper/main.pdf"].startswith(b"%PDF-"), "PDF check")
    ensure("All divisor, division, series, recurrence and subset checks passed."
           in text(data, "logs/check.log"), "Missing arithmetic sweep")
    ensure("All examples passed." in text(data, "logs/examples.log"), "Missing example check")
    if "logs/fresh.log" in data:
        ensure("replaying Audit with --fresh" in text(data, "logs/fresh.log"), "Unexpected fresh log")


def make_manifest(data):
    return "".join(f"{digest(blob)}  {name}\n" for name, blob in sorted(data.items())).encode("utf-8")


def readback(path, data):
    with zipfile.ZipFile(path) as z:
        expected = {"SymmetricFive/" + k: v for k, v in data.items()}
        ensure(sorted(z.namelist()) == sorted(expected), "Archive entry mismatch")
        for name, blob in expected.items():
            ensure(z.read(name) == blob, "Archive byte mismatch " + name)


def package(data):
    data = dict(data)
    data["SHA256SUMS"] = make_manifest(data)
    with tempfile.TemporaryDirectory(dir=ROOT.parent, prefix=".symmetric-five-") as folder:
        tmp = Path(folder) / ARCHIVE.name
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for name, blob in sorted(data.items()):
                entry = zipfile.ZipInfo("SymmetricFive/" + name, (2026, 12, 26, 0, 0, 0))
                entry.create_system = 3
                entry.external_attr = 0o100644 << 16
                z.writestr(entry, blob, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
        readback(tmp, data)
        MANIFEST.write_bytes(data["SHA256SUMS"])
        tmp.replace(ARCHIVE)
    readback(ARCHIVE, data)
    print("Read back", len(data), "archive entries from", ARCHIVE)
    print("ZIP SHA-256", digest(ARCHIVE.read_bytes()))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="only verify this checkout against SHA256SUMS")
    args = cli.parse_args()
    data = sources()
    check_evidence(data)
    if args.check:
        ensure(MANIFEST.read_bytes() == make_manifest(data), "SHA256SUMS differs from extracted source")
        print("Verified all", len(data), "manifest entries and the recorded build evidence.")
    else:
        package(data)


if __name__ == "__main__":
    main()
