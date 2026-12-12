"""Exact lattice check for the leading graphs, before exceptional parameters.

A row is (L,m,p). Count parameters d>0 divisible by p, with r increasing
positive shifts of parity d and span max(Ld,md+largest shift). Include both
orientations. This tests the lattice identities, not the graph classification.
"""
import json
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm
from pathlib import Path

ROWS = {
    "even": [(14, 5, 1), (15, 6, 1)],
    "odd": [(14, 5, 2), (15, 6, 2), (26, 7, 1), (26, 7, 1), (27, 8, 1)],
}


def counted(L, m, p, r, N):
    """Difference unrestricted cumulative counts using actual parity ranges."""
    out = [0]
    prev = 0
    for n in range(1, N+1):
        total = 0
        for d in range(p, n//L+1, p):
            shifts = range(1 if d % 2 else 2, n-m*d+1, 2)
            total += 2 * comb(len(shifts), r)
        out.append(total-prev)
        prev = total
    return out


def series(L, m, p, r, N):
    """Second computation using a generating function for the largest shift.

    K=ceil((L-m)d/2) shifts fit under the fixed span Ld. An excess 2j,
    j>=1, leaves binom(K+j-1,r-1) choices for the smaller shifts.
    Vandermonde gives the Horner expansion with multiplier z^2/(1-z^2).
    """
    assert (L-m) % 2 == 1
    out = [0]*(N+1)
    for i in range(r+1):
        conv = [0]*(N+1)
        for n in range(2, N+1):
            conv[n] = conv[n-2]+out[n-2]
        for d in range(p, N//L+1, p):
            conv[L*d] += 2*comb(((L-m)*d+1)//2, i)
        out = conv
    return out


def interpolate(L, m, p, r):
    """Fit the degree-r term in each residue class with four extra checks."""
    T = 2*L  # d advances by two and K increases by L-m
    N = (r+5)*T
    exact = counted(L, m, p, r, N)
    assert exact == series(L, m, p, r, N)
    base = Q(L-m, L)
    slopes = []
    for a in range(T):
        diffs = exact[a or T::T]
        assert len(diffs) == r+5
        for _ in range(r):
            diffs = [b-a0 for a0, b in zip(diffs, diffs[1:])]
        assert len(set(diffs)) == 1
        slope = Q(diffs[0], factorial(r)*T**r)
        # Compute the density by testing one complete congruence period.
        u = lcm(p, 2)
        delta = Q(sum(d % p == 0 and ((m+1)*d-a) % 2 == 0
                      for d in range(1, u+1)), u)
        g = gcd(2, L*p)
        assert 2*delta == Q(g, p)*(a % g == 0)
        formula = base**r * (a % (L*p) == 0) + 2*delta*(1-base**r)/m
        assert slope == Q(2, 2**r*factorial(r))*formula
        slopes.append(slope)
    assert sum(slopes)/T/(r+1) == (
        2*(1-base**(r+1))/(m*p*2**r*factorial(r+1)))
    return slopes


def aggregate(rows, h):
    # Integer arithmetic on the full joint leading period.
    tables = [interpolate(*row, h-1) for row in rows]
    T = lcm(*(L*p for L, m, p in rows))
    for table in tables:
        assert all(table[i] == table[(i+T) % len(table)] for i in range(len(table)))
    den = lcm(*(x.denominator for table in tables for x in table))
    ints = [[int(x*den) for x in table] for table in tables]
    joint = [sum(t[n % len(t)] for t in ints) for n in range(T)]
    assert joint[1] == min(joint)
    assert joint[0] > max(joint[1:])  # proves this period is minimal
    return dict(period=T, levels=len(set(joint)), minimum=str(Q(joint[1], den)),
                maximum=str(Q(joint[0], den)), mean_over_h=str(Q(sum(joint), T*den*h)))


def main():
    report = {"rows": ROWS, "lattice_series_coefficients": 0,
              "classes_interpolated": 0, "joint_residues": 0, "by_k": {}}
    for h in range(2, 9):
        for parity, rows in ROWS.items():
            data = aggregate(rows, h)
            report["by_k"][2*h+(parity == "odd")] = data
            classes = sum(2*L for L, m, p in rows)
            report["classes_interpolated"] += classes
            report["lattice_series_coefficients"] += classes*(h+4)
            report["joint_residues"] += data["period"]
    if Path("/words.json").exists():
        words = json.loads(Path("/words.json").read_text())
        for parity, rows in ROWS.items():
            source = words[parity]
            assert sorted((v["L"], v["m"], v["period"]) for v in source["accepted"]) == rows
            for k, coeff in source["leading"].items():
                assert report["by_k"][int(k)]["mean_over_h"] == coeff
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
