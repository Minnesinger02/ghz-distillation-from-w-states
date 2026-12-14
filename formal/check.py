"""Build S7 and check the complete local theorem inventory and axiom reports."""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    # Leave Lake diagnostics visible, keeping them separate from Lean reports.
    result = subprocess.run(cmd, cwd=HERE, text=True, encoding="utf-8",
                            capture_output=True)
    if result.stderr:
        print(result.stderr, end="", file=sys.stderr)
    result.check_returncode()
    if "declaration uses 'sorry'" in result.stderr + result.stdout:
        raise ValueError("Unfinished declaration detected")
    return result.stdout


REPORT = re.compile(
    r"^'S7\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.M)


def dependencies(text, names):
    results = REPORT.findall(text)
    if [name for name, _ in results] != names:
        raise ValueError("Missing, reordered or duplicate axiom report")
    # Do not ignore a malformed extra report just because its name is unexpected.
    if "'S7." in REPORT.sub("", text):
        raise ValueError("Unparsed Lean declaration in audit output")
    mapping = {}
    for name, report in results:
        axioms = frozenset(report.replace(",", " ").split())
        if axioms - ALLOWED:
            raise ValueError(f"Unexpected dependency in {name}: {axioms - ALLOWED}")
        mapping[name] = axioms
    return mapping


def audit():
    modules = sorted((HERE / "S7").glob("*.lean"))
    root = (HERE / "S7.lean").read_text(encoding="utf-8")
    entry = (HERE / "Audit.lean").read_text(encoding="utf-8")
    names = []
    for source in modules:
        if f"public import S7.{source.stem}" not in root.splitlines():
            raise ValueError(f"Module absent from S7.lean: {source.name}")
        code = source.read_text(encoding="utf-8")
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
    output = run("lake", "env", "lean", "Audit.lean")
    observed = dependencies(output, names)
    expected = dependencies((HERE / "axioms.txt").read_text(encoding="utf-8"), names)
    if observed != expected:
        raise ValueError("Axiom dependencies changed. Review axioms.txt.")
    used = set().union(*observed.values())
    print(f"Checked {len(names)} declarations in {len(modules)} modules.")
    print("Axioms used:", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    try:
        audit()
    except subprocess.CalledProcessError as exc:
        print(exc.stdout, file=sys.stderr)
        raise
