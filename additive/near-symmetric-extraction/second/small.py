"""Finite necessary-condition filter for a missed m-orbit cover."""
from json import dumps
from math import comb


def up(n, d):
    return (n + d - 1) // d


def test():
    tested = 0
    left = []
    for m in (2, 3):
        for delta in (0, 1):
            for b in range(2, 1600):
                for k in range(2 + (b + 1) % 2, b + 1, 2):
                    tested += 1
                    f = b + k + 2*m - 1 - delta
                    a = f-b
                    r = (f + delta)//2
                    c = 2*m-1-delta
                    top = min(b, k+m-delta)
                    # Cauchy for b-uniform supports on f core points.
                    den = b*b-f*(b-k)
                    if den > 0:
                        top = min(top, f*k//den)
                    if top <= m:
                        continue
                    # If all legal m-sets are covered, even the trivial
                    # upper bound on the number covered must suffice.
                    if top * comb(a, m) < (2**m * comb(r-delta, m) +
                                         delta * 2**(m-1) * comb(r-delta, m-1)):
                        continue
                    h = 1
                    for j in range(m-1, 0, -1):
                        h = up(h*(f-2*j), a-j)
                    for L in range(m+1, top+1):
                        if L*a < h*f:
                            continue
                        q, rem = divmod(L*a, f)
                        slack = c*comb(L,2) - (f*comb(q,2) + rem*q)
                        if slack < 0:
                            continue
                        # A point in at most q blocks must meet each
                        # other point except its mate in some block.
                        if a - 1 > c*q:
                            continue
                        left.append([m, delta, b, k, L])
    return {'b_max': 1599, 'tested': tested, 'remaining': left}


if __name__ == '__main__':
    print(dumps(test(), indent=2))
