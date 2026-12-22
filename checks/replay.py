"""Check the supplied files, run both test suites, optionally rebuild TeX."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def hashes():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        if name in seen or not path.resolve().is_relative_to(ROOT):
            raise SystemExit(f"Bad manifest entry: {name}")
        seen.add(name)
        if digest != hashlib.sha256(path.read_bytes()).hexdigest():
            raise SystemExit(f"SHA-256 mismatch: {name}")
    required = {"main.tex", "main.pdf", "README.md", "CITATION.cff", "lean-toolchain",
                "checks/Arithmetic.lean", "checks/test.py", "checks/replay.py"}
    if seen != required:
        raise SystemExit(f"Unexpected manifest contents: {seen ^ required}")
    print(f"{len(seen)} file digests match.", flush=True)


def verify_lean():
    lean = os.environ.get("LEAN", "lean")
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True)
    if f"version {pin}," not in version:
        raise SystemExit(f"Expected Lean {pin}, got {version.strip()}")
    run = subprocess.run([lean, "-j1", "checks/Arithmetic.lean"], cwd=ROOT,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    expected = {"family", "first", "secondIdentity", "second", "thirdIdentity", "third",
                "deletion", "pairMaximum", "witness", "increment", "pairSlack", "rounding"}
    for line in run.stdout.splitlines():
        if not line.strip():
            continue
        name, _, axioms = line.partition(" depends on axioms: ")
        if not name.startswith("'Cyclic.") or not axioms.startswith("["):
            raise SystemExit("Unexpected Lean output.")
        expected.remove(name[8:-1])
        if set(axioms.strip("[]").split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom: {line}")
    if expected:
        raise SystemExit(f"Missing checks: {expected}")


def typeset():
    # Rebuild in a fresh folder, without touching the distributed PDF.
    with tempfile.TemporaryDirectory() as d:
        target = Path(d)
        shutil.copyfile(ROOT / "main.tex", target / "main.tex")
        for _ in range(3):
            result = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                     "-interaction=nonstopmode", "main.tex"], cwd=d,
                                    capture_output=True, text=True, errors="replace")
            if result.returncode:
                raise SystemExit(result.stdout[-2000:])
        log = (target / "main.log").read_text(errors="replace")
        if any(msg in log for msg in ("Warning:", "Overfull", "Underfull", "Missing character")):
            raise SystemExit("Check LaTeX warnings in a manual build.")
        if (target / "main.pdf").read_bytes() == (ROOT / "main.pdf").read_bytes():
            print("Clean PDF build is byte-identical.")
        else:
            print("TeX compiled. PDF bytes differ. Compare TeX versions and fonts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also run pdfLaTeX three times")
    args = parser.parse_args()
    hashes()
    verify_lean()
    subprocess.run([sys.executable, "-B", "checks/test.py"], cwd=ROOT, check=True)
    if args.pdf:
        typeset()
