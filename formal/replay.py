"""Replay each local proof module separately using the Lean toolchain kernel.

Run 'lake env python3 replay.py' from formal/ after 'lake build'.
"""
from pathlib import Path
import subprocess


def main():
    root = Path(__file__).resolve().parent
    modules = sorted((root / "S7").glob("*.lean"))
    if not modules:
        raise RuntimeError("No proof modules found")
    for path in modules:
        name = "S7." + path.stem
        print(f"Checking {name}", flush=True)
        subprocess.run(["leanchecker", "--verbose", name], cwd=root, check=True)
    print(f"Replayed {len(modules)} local proof modules.")


if __name__ == "__main__":
    main()
