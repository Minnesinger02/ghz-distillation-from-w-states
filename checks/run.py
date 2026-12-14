"""Run every numerical regression file and stop on the first failure."""
from pathlib import Path
import platform
import subprocess
import sys
import numpy
import scipy
import mpmath


def main():
    base = Path(__file__).resolve().parent
    tests = sorted(base.glob("verify_s7*.py"))
    if len(tests) < 7:
        raise RuntimeError("Missing test files")
    if not __debug__:
        raise RuntimeError("Tests require assertions. Disable -O and PYTHONOPTIMIZE.")
    print("Python", platform.python_version(), "NumPy", numpy.__version__,
          "SciPy", scipy.__version__, "mpmath", mpmath.__version__, flush=True)
    for path in tests:
        print("\nRunning", path.name, flush=True)
        subprocess.run([sys.executable, "-B", path.name], cwd=base, check=True)
    print("\nAll",len(tests),"verification scripts completed successfully.")


if __name__ == "__main__":
    main()
