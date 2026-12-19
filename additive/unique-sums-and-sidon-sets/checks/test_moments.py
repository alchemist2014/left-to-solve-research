"""Independent exact checks for the span and reversed-filter arguments."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

root = Path(__file__).resolve().parents[1]


def convolve(A, v):
    out = [0] * (A[-1]+len(v))
    for a in A:
        for i, x in enumerate(v):
            out[a+i] += x
    return out


def check(A, L):
    # Compress gaps and verify that every short distance is unchanged.
    n = len(A)
    B = [0]
    for a, b in zip(A, A[1:]):
        B.append(B[-1] + min(b-a, L+1))
    D = B[-1]
    assert sorted(b-a for a, b in combinations(B, 2)
                  if b-a <= L) == list(range(1, L+1))
    J = L*(L+1)*(L+2)
    u = convolve(A, [6*i*(L+1-i) for i in range(L+2)])
    W = sum(int(bool(x or y)) for x, y in zip(u, u[1:]))
    assert W == D + L + 1 and sum(u) == n*J
    e = Q(sum((x-y)**2 for x, y in zip(u, u[1:])), J*J)
    m = Q(sum(x*x+x*y+y*y for x, y in zip(u, u[1:])), 3*J*J)
    assert e == Q(12*(n-1), J)
    assert m == 1+Q((n-1)*(6*(L+1)**2-4), 5*J)
    assert W >= n*n/m + m*m/(n*n*e)
    assert D > n*n-L-Q(6*n**3, 5*L)+Q(L**3, 12*n**3)
    if D <= n*n:
        assert 5*L**4 - 60*L**2*n**3 - 72*n**6 < 0
    for c in (4, 7):
        z = L*(L+1)
        v = [L+c*(L-2*j) for j in range(L+1)]
        g, h = convolve(B, v), convolve(B, v[::-1])
        delta = Q(c*(L+2), 3)
        assert sum(g) == sum(h) == n*z
        assert sum(i*(y-x) for i, (x, y) in enumerate(zip(g,h))) == z*n*delta
        assert sum(i*(y*y-x*x) for i, (x, y) in enumerate(zip(g,h))) == (
            z*z*delta*(1+Q(2*(n-1), L+1)))
        E = Q(D+L+1-n*n, n*n) + Q(n-1, L+1)*(1+Q(c*c*(L+2), 3*L))
        for filt in (g, h):
            assert sum((n*x-z)**2 for x in filt) == (n*z)**2*E
        assert delta*abs(1-Q(2*(n-1), L+1)) <= (D+L)*E


small = cases = nonsidon = 0
for mask in range(1, 1 << 16):
    A = (0,) + tuple(i+1 for i in range(16) if mask >> i & 1)
    diffs = Counter(b-a for a, b in combinations(A, 2))
    if diffs[1] != 1:
        continue
    small += 1
    if max(diffs.values()) > 1:
        nonsidon += 1
    L = 1
    while diffs[L] == 1:
        check(A, L)
        cases += 1
        L += 1
print(f"All 65,535 translated sets with 2+ marks, diameter <=16, examined. "
      f"{small} have a run, including {nonsidon} with a repeated larger distance. "
      f"{cases} (set, length) pairs checked.")
large = 0
for path in sorted((root/"runs").glob("full-*.json")):
    data = json.loads(path.read_text())
    for A in data["solutions"]:
        check(A, data["target"])
        large += 1
print(f"Also verified {large} archived rulers at the search threshold.")
