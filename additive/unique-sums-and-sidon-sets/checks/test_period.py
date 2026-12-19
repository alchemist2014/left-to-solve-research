"""Check the period inequality, including missing and repeated distances."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def square_sum(u):
    return sum(a*a+a*b+b*b for a, b in zip(u, u[1:]))


def check(A, L, stats):
    freq = Counter(b-a for a, b in combinations(A, 2))
    n = len(A)
    delta = sum(abs(1-freq[d]) for d in range(1, L+1))
    J = L*(L+1)*(L+2)
    g = [6*i*(L+1-i) for i in range(L+2)]
    B = Q(6*(L+1)**2-4, 5*J)
    assert square_sum(g) == 3*J*J*B
    u = [0]*(A[-1]+len(g))
    for a in A:
        for i, t in enumerate(g):
            u[a+i] += t
    assert sum(u) == n*J
    m = Q(square_sum(u), 3*J*J)
    e = Q(sum((a-b)**2 for a, b in zip(u, u[1:])), J*J)
    assert abs(m-1-(n-1)*B) <= 2*delta*B
    assert 0 < e <= Q(12*(n-1+2*delta), J)
    # 1/3 is a rational upper bound for gamma_0 squared.
    lhs = m**4/(36*(n-1+2*delta)*n**4)*J
    for v in range(L+1, 19):
        values = [0]*v
        for j, t in enumerate(u):
            values[j % v] += t
        T = Q(square_sum(values + [values[0]]), 3*J*J)-m
        hits = [sum(abs(d-j*v) <= L for j in range(1, (d+L)//v+1))
                for d in freq]
        E = sum(freq[d]*number for d, number in zip(freq, hits))
        assert 0 <= T <= 2*B*E
        assert lhs <= v*m*m/(n*n)-m+2*T
        stats['periods'] += 1
        stats['inexact'] += bool(delta)
        stats['double_counts'] += any(number > 1 for number in hits)
        stats['touching'] += v == L+1


if __name__ == "__main__":
    lo = Q(7071, 5000)
    assert lo**2 < 2
    assert ((3-2*lo)*(1+3*Q(22, 7)/4))**2 < Q(1, 3)
    stats = Counter()
    for mask in range(1, 1 << 9):
        A = (0,) + tuple(i+1 for i in range(9) if mask >> i & 1)
        for L in range(1, 9):
            check(A, L, stats)
    print("Folded moment and error inequalities passed.", dict(sorted(stats.items())))
