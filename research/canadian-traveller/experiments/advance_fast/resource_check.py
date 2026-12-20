"""Stress iterative traversal, target reuse and cache eviction on a large cycle."""

import argparse
from itertools import product
from math import gcd
from pathlib import Path
import resource
import subprocess
import tempfile
from time import perf_counter

from .test_runner import ALL_MODES, RUNNER, answer, request


def run(n, states):
    stride = 104729 if gcd(104729, n) == 1 else 1

    def vertex(i):
        return (i * stride + 17) % n

    lines, expected = [], []
    for i in [0, *range(1, states + 1), 1, 0]:
        source = n - 2 - i
        # One incident deletion leaves a long chain with a unique route.
        # The clear control also takes the shorter forward side of the cycle.
        failed = (source - 1,) if i else ()
        for mode, advance in product(ALL_MODES, (0, 1)):
            j = len(lines)
            lines.append(request(j, vertex(source), vertex(n-1), 88, mode, advance, failed))
            expected.append(answer(j, i+1, range(source, n-1), []))
    with tempfile.TemporaryDirectory(dir=RUNNER.parent) as scratch:
        graph = Path(scratch, "cycle.txt")
        with graph.open("w") as out:
            out.write(f"{n} {n}\n")
            for i in range(n):
                out.write(f"{vertex(i)} {vertex(i+1)} 1 1 1\n")
        start = perf_counter()
        result = subprocess.run([RUNNER, graph], input="".join(lines), text=True,
                                stdout=subprocess.PIPE, check=True)
        elapsed = perf_counter() - start
        if result.stdout.splitlines() != expected:
            raise ValueError("cycle trace mismatch")
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"{n} vertices, {n} links, {len(lines)} requests, "
              f"{elapsed:.3f} s, peak child RSS {peak} KiB on Linux")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, default=1_000_000)
    parser.add_argument("--states", type=int, default=12)
    args = parser.parse_args()
    if args.states < 1 or args.vertices < 2*args.states + 5:
        parser.error("too few states or vertices")
    run(args.vertices, args.states)
