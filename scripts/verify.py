"""Recompile the local package, audit the statements, and replay their kernels.

Run with Python 3.10+ after obtaining the pinned toolchain and Mathlib cache.
The default removes only Lake's generated build outputs for SymmetricFive.
Use --incremental to preserve this build, or --fresh-replay to additionally
ask the bundled checker to replay the transitive imports of Audit from scratch.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "logs"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "4.33.1"
PKG = "SymmetricFive"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROHIBITED = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by|run_tac|run_cmd|extern)\b"
    r"|^\s*(?:(?:private|protected)\s+)?(?:axiom|axioms|constant|constants)\s+", re.M)
CORE = {"SymmetricFive." + t for t in [
    "complementary_five", "complementary_five_of_pos", "symmetric_five",
    "semigroup_five", "labeled_semigroup", "certified_five", "Window.labeled_sums",
    "example_61", "example_79", "polynomial_of_counts", "counts_of_eq", "pack", "coins",
    "Window.hall", "Window.collision", "eight_tests_iff", "testModuli_card", "counts_from_tests",
    "Window.disjoint_targets", "Window.reflection", "Window.three_values",
]} | {"M4C.gly_positivity", "StatementAudit.expanded_symmetric",
      "StatementAudit.expanded_complementary", "StatementAudit.four_positions"}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def log_file(name):
    f = (LOGS / name).open("w", encoding="utf-8", newline="\n")
    print(stamp(), "LEAN_NUM_THREADS=" + os.environ["LEAN_NUM_THREADS"], file=f, flush=True)
    return f


def run(f, *args):
    cmd = "$ " + " ".join(str(a) for a in args)
    print(cmd, file=f, flush=True)
    print(cmd, flush=True)
    start = monotonic()
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    msg = p.stdout.rstrip()
    print(msg, file=f)
    print(f"Exit code {p.returncode} ({monotonic()-start:.1f} s)", file=f, flush=True)
    print(msg, flush=True)
    p.check_returncode()
    return msg


def verify(options):
    os.chdir(ROOT)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    LOGS.mkdir(exist_ok=True)
    sources = [Path("SymmetricFive.lean"), Path("Certificates.lean"),
               *sorted(Path(PKG).rglob("*.lean")), Path("Audit.lean")]
    modules = {".".join(p.with_suffix("").parts) for p in sources}
    inputs = [Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"), *sources]
    hashes = {path: sha256(path.read_bytes()).hexdigest() for path in inputs}
    with log_file("build.log") as log:
        require("version " + LEAN + "," in run(log, "lean", "--version"), "Wrong Lean version")
        run(log, "lake", "--version")
        manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
        require(manifest["name"] == PKG, "Wrong project")
        deps = {p["name"]: p["rev"] for p in manifest["packages"]}
        require(deps.get("mathlib") == PIN, "Unexpected Mathlib pin")
        for name, commit in deps.items():
            path = Path(".lake/packages") / name
            found = run(log, "git", "-C", path.as_posix(), "rev-parse", "HEAD")
            require(found == commit, "Wrong dependency revision for " + name)
        for path in sources:
            text = path.read_text(encoding="utf-8")
            require(not PROHIBITED.search(text), "Inspect prohibited token in " + str(path))
        for path, digest in hashes.items():
            print(digest, path.as_posix(), file=log)
        print(f"Checked {len(sources)} Lean files and {len(deps)} dependency pins.", file=log)
        if not options.incremental:
            target = Path(".lake/build")
            require(target.resolve() == ROOT / ".lake/build", "Unexpected build path")
            run(log, "lake", "clean", PKG)
            require(not target.exists() or not any(target.rglob("*.olean")), "Stale project modules")
            print("No project .olean files before build. Dependency cache retained.", file=log)
        run(log, "lake", "build")
    with log_file("axioms.log") as log:
        out = run(log, "lake", "env", "lean", "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
        out += "\n" + run(log, "lake", "env", "lean", "Certificates.lean")
        reports = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", out)
        checks = [name for audit in ("Audit.lean", "Certificates.lean")
                  for name in re.findall(r"^#print axioms (\S+)", Path(audit).read_text(encoding="utf-8"), re.M)]
        require(CORE <= set(checks), "Missing required statement")
        require(sorted(checks) == sorted(name for name, _ in reports), "Incomplete axiom report")
        for name, axioms in reports:
            used = {a.strip() for a in axioms.split(",") if a.strip()}
            require(used <= ALLOWED, f"Unexpected axiom for {name}: {used - ALLOWED}")
        print(f"Checked {len(reports)} dependency lists against the allowlist.", file=log)
    with log_file("kernel.log") as log:
        out = run(log, "lake", "env", "leanchecker", "--verbose", PKG, "Audit", "Certificates")
        replayed = set(re.findall(r"^replaying (\S+)", out, re.M))
        require(replayed == modules, f"Kernel replay difference: {replayed ^ modules}")
        print(f"Replayed all {len(modules)} modules against their imports.", file=log)
    if options.fresh_replay:
        with log_file("fresh.log") as log:
            out = run(log, "lake", "env", "leanchecker", "--verbose", "--fresh", "Audit")
            require("replaying Audit with --fresh" in out, "No fresh replay recorded")
    for path, digest in hashes.items():
        require(sha256(path.read_bytes()).hexdigest() == digest, "File changed while checking " + str(path))
    print(stamp(), "Build, statements, axiom checks and replay succeeded.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--incremental", action="store_true")
    cli.add_argument("--fresh-replay", action="store_true")
    verify(cli.parse_args())
