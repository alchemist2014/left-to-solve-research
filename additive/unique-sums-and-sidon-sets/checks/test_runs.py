"""Differential tests, independent of the bit shifts in runs/search.cpp."""
from itertools import combinations
import json
import subprocess
import sys


def valid(a, t):
    ds = [y-x for x, y in combinations(a, 2)]
    return (len(set(ds)) == len(ds) and set(range(1, t+1)) <= set(ds)
            and max(y-x for x, y in zip(a, a[1:])) <= t
            and (len(a) == 2 or a[1] < a[-1]-a[-2]))


def slow(n, t, span):
    return {a for tail in combinations(range(1, span+1), n-1)
            if valid(a := (0,) + tail, t)}


def run(n, t, span):
    result = subprocess.run([sys.argv[1], str(n), str(t), str(span)],
                            check=True, text=True, capture_output=True)
    data = json.loads(result.stdout)
    rows = {tuple(a) for a in data["solutions"]}
    assert len(rows) == len(data["solutions"])
    assert all(len(a) == n and a[0] == 0 and a[-1] <= span and valid(a, t)
               for a in rows)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without Python optimization.")
    count = 0
    for n in range(2, 7):
        for t in range(1, n*(n-1)//2 + 2):
            for span in {min(3*t, 18), min(2*t, 21)}:
                assert run(n, t, span) == slow(n, t, span), (n, t, span)
                count += 1
    for n, L in enumerate([1, 3, 6, 9, 13, 18, 21, 28], 2):
        assert run(n, L, 3*L)
        assert not run(n, L+1, 2*(L+1))
    print(f"Matched {count} direct subset enumerations and all 8 small maxima.")
