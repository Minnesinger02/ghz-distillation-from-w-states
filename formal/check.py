"""Build S7 and check the complete local theorem inventory and axiom reports."""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    return subprocess.run(cmd, cwd=HERE, text=True, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout


def audit():
    modules = sorted((HERE / "S7").glob("*.lean"))
    root = (HERE / "S7.lean").read_text()
    entry = (HERE / "Audit.lean").read_text()
    names = []
    for source in modules:
        if f"public import S7.{source.stem}" not in root.splitlines():
            raise ValueError(f"Module absent from S7.lean: {source.name}")
        code = source.read_text()
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", code):
            raise ValueError(f"Unexpected proof feature: {source.name}")
        names += re.findall(r"^(?:@\[[^\n]*?\] )?(?:theorem|lemma) (\w+)", code, re.M)
    if len(set(names)) != len(names) or not names:
        raise ValueError("Missing or duplicated theorem names")
    requested = re.findall(r"^#print axioms S7\.(\w+)$", entry, re.M)
    if requested != names:
        raise ValueError("Audit.lean is out of sync with the source declarations")
    print(run("lake", "env", "lean", "--version").strip())
    build = run("lake", "build")
    print(build.rstrip())
    if "declaration uses 'sorry'" in build:
        raise ValueError("Unfinished declaration detected")
    output = run("lake", "env", "lean", "Audit.lean")
    results = re.findall(
        r"'S7\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output)
    if [name for name, _ in results] != names:
        raise ValueError("Missing axiom output or unexpected Lean message\n" + output)
    used = set()
    for name, report in results:
        axioms = set(report.replace(",", " ").split())
        if axioms - ALLOWED:
            raise ValueError(f"Unexpected dependency in {name}: {axioms - ALLOWED}")
        used.update(axioms)
    if output.strip() != (HERE / "axioms.txt").read_text().strip():
        raise ValueError("Axiom output changed. Review the difference from axioms.txt.")
    print(f"Checked {len(names)} declarations in {len(modules)} modules.")
    print("Axioms used:", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    try:
        audit()
    except subprocess.CalledProcessError as exc:
        print(exc.stdout, file=sys.stderr)
        raise
