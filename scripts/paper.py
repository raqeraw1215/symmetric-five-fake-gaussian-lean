"""Typeset the article and inspect the PDF. Requires Tectonic and pypdf.

Add --render for page images using Poppler. Use --inspect-only to check the
existing PDF without typesetting. All paths are relative to the project root.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

import pypdf

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper/main.tex"
PDF = TEX.with_suffix(".pdf")
LOGS = ROOT / "logs"
TMP = ROOT / ".work/typeset"


def require(test, message):
    if not test:
        raise RuntimeError(message)


def call(args, env=None):
    result = subprocess.run(args, check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace", env=env)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def typeset():
    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = "1798243200"
    if os.name == "nt":
        env["FONTCONFIG_FILE"] = str(ROOT / "scripts/windows-fonts.conf")
    TMP.mkdir(parents=True, exist_ok=True)
    version = call(["tectonic", "--version"], env)
    args = ["tectonic", "--keep-logs", "--outdir", ".work/typeset", "paper/main.tex"]
    output = call(args, env)
    trace = (TMP / "main.log").read_text(encoding="utf-8", errors="replace")
    messages = re.findall(r"^.*(?:[Ww]arning:|[Oo]verfull|[Uu]nderfull|undefined references|"
                          r"undefined citations|^! ).*$", trace + "\n" + output, flags=re.M)
    log = (version + "\nSOURCE_DATE_EPOCH=" + env["SOURCE_DATE_EPOCH"] +
           "\n$ " + " ".join(args) + "\n" + output + "\n")
    (LOGS / "latex.log").write_text(log, encoding="utf-8", newline="\n")
    require(not messages, "\n".join(messages))
    compiled = (TMP / "main.pdf").read_bytes()
    require(compiled.startswith(b"%PDF-"), "Typesetting did not produce a PDF")
    PDF.write_bytes(compiled)


def inspect():
    doc = pypdf.PdfReader(PDF, strict=True)
    fonts = set()
    urls = set()
    destinations = set(doc.named_destinations)
    internal = 0
    require(len(doc.pages) == 6, "Inspect pagination")
    report = [f"pypdf {pypdf.__version__}", str(doc.metadata.title)]
    for num, p in enumerate(doc.pages, 1):
        w, h = float(p.mediabox.width), float(p.mediabox.height)
        require(abs(w - 595.28) < 0.1 and abs(h - 841.89) < 0.1, "Unexpected paper size")
        text = p.extract_text()
        require(not any(s in text for s in ("??", "[?]", "[VERIFY]", "\ufffd")), "Inspect page text")
        require(text.strip().endswith(str(num)), f"Check footer on page {num}")
        require(len(text) > 1100, f"Short page {num}")
        report.append(f"Page {num}   A4   {len(text)} extracted characters")
        for ref in p["/Resources"]["/Font"].values():
            font = ref.get_object()
            desc = font.get("/FontDescriptor")
            if desc is None and "/DescendantFonts" in font:
                desc = font["/DescendantFonts"][0].get_object()["/FontDescriptor"]
            name = str(font["/BaseFont"]).lstrip("/")
            require(desc is not None and any(k in desc.get_object()
                    for k in ("/FontFile", "/FontFile2", "/FontFile3")), "Font not embedded " + name)
            fonts.add(name)
        for ref in p.get("/Annots", []):
            obj = ref.get_object()
            action = obj.get("/A", {})
            if "/URI" in action:
                u = str(action["/URI"])
                require(u.startswith("https://") and " " not in u, "Unexpected external URI " + u)
                urls.add(u)
            dest = obj.get("/Dest", action.get("/D"))
            if isinstance(dest, str):
                require(dest in destinations, "Missing named PDF destination " + dest)
                internal += 1
    require(len(urls) >= 13 and internal >= 20, "Unexpected reference count")
    report += [f"All {len(fonts)} font subsets embedded.", *sorted(fonts),
               f"Internal links with valid named destinations: {internal}",
               f"Distinct external links: {len(urls)}", *sorted(urls)]
    for file in (TEX, PDF):
        report.append(sha256(file.read_bytes()).hexdigest() + "  " + file.relative_to(ROOT).as_posix())
    report.append("PDF checks passed.")
    (LOGS / "pdf.log").write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(report[:9]), report[-1], sep="\n")


if __name__ == "__main__":
    os.chdir(ROOT)
    LOGS.mkdir(exist_ok=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    if not args.inspect_only:
        typeset()
    inspect()
    if args.render:
        TMP.mkdir(parents=True, exist_ok=True)
        call(["pdftoppm", "-r", "110", "-png", str(PDF), str(TMP / "page")])
        print("Rendered all pages for inspection under .work/typeset.")
