"""Replay eleven deterministic outputs. Requires Python 3 and a C++17 compiler."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CASES = [
    ("moduli/prior_minima.py", [], "moduli/prior_minima.json"),
    ("independent/moduli.cpp", ["--all-sizes-47"], "independent/mod47.txt"),
    ("moduli/check.py", [], "moduli/results.json"),
    ("moduli/balanced.py", [], "moduli/balanced.json"),
    ("moduli/crosscheck.py", [], "moduli/crosscheck.json"),
    ("fringes/check.py", ["31", "300"], "fringes/results.json"),
    ("fringes/energy.py", [], "fringes/energy.json"),
    ("containers/factorizations.py", [], "containers/factorizations.json"),
    ("independent/block_test.py", [], "independent/block_test.json"),
    ("independent/verify.cpp", [], "independent/results.txt"),
    ("independent/moduli.cpp", [], "independent/moduli.txt"),
]


def check(case):
    source, args, expected = case
    with tempfile.TemporaryDirectory() as directory:
        if source.endswith(".cpp"):
            binary = Path(directory) / "check"
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                            str(ROOT / source), "-o", str(binary)], check=True)
            command = [str(binary)]
        else:
            command = [sys.executable, "-B", str(ROOT / source)]
        output = subprocess.check_output(command + args, cwd=ROOT)
        if output != (ROOT / expected).read_bytes():
            raise ValueError(f"Mismatch in {expected}")
        return f"Matched {expected}"


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=2) as pool:
        for result in pool.map(check, CASES):
            print(result, flush=True)
