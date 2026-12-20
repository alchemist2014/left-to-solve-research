"""Independent finite checks of the two hazard inequalities and fractional stop accounting."""

from fractions import Fraction as F
from math import ceil


def hazard():
    # Enumerate all budgets exactly, retaining probabilities as counts with denominator M.
    tested = 0
    for M in (2, 4, 8, 16, 32, 64):
        for D in range(1, 20):
            for m in range(1, D + 1):
                thresholds = [F(m * M, j) for j in range(1, M + 1)]
                if not (sum(thresholds) <= m * M * M.bit_length()):
                    raise AssertionError('sum(thresholds)<=m*M*M.bit_length()')
                v = sum(t >= D for t in thresholds)
                if not (v * D <= m * M and bool(v) == (m * M >= D)):
                    raise AssertionError('v*D<=m*M and bool(v)==(m*M>=D)')
                if 2 * sum(t >= 2 * m for t in thresholds) != M:
                    raise AssertionError('exact doubling probability changed')
                for N in (2, 3, 9):
                    for part in range(0, 2 * D + 3):
                        price = F(part * N, N + 1)
                        both = sum(t >= D and t >= price for t in thresholds)
                        outside = sum(price <= t < D for t in thresholds)
                        for paid in (0, outside):
                            rhs = D * (v + paid) + D
                            # On S, a regular fair slot can incur its full price
                            # only under the fair autonomous comparison.
                            if not (price * (2 * paid + both) <= rhs):
                                raise AssertionError('price*(2*paid+both)<=rhs')
                            # A compulsory slot is charged up to D/2 on coverage.
                            if not (2 * price * paid + F(D * v, 2) <= rhs):
                                raise AssertionError('2*price*paid+F(D*v,2)<=rhs')
                            tested += 2
    print('finite exact hazard endpoints', tested)


def weights():
    tested = 0
    for K in (2, 3, 5, 11, 41, 129, 2704):
        ell = (2 * K - 1).bit_length()
        M = 1 << ((K**4 - 1).bit_length())
        for N in (2, 3, 9):
            a = 8 * N * ell
            for T in (F(1), F(11, 13), F(10**20 + 5, 37)):
                eta = F(1, N)
                G = (1 + eta) * T
                for denominator in (2, 3, 4, 8, 32):
                    delta = T / (denominator * a)
                    p = F(ceil(M * a * delta / T), M)
                    if not (0 <= p <= 1 and p >= a * delta / T and p < a * delta / T + F(1, M)):
                        raise AssertionError('0<=p<=1 and p>=a*delta/T and p<a*delta/T+F(1,M)')
                    draws = eta * T // delta + 1
                    if draws < K:
                        if not ((1 - p) ** draws <= F(1, 2 ** (8 * ell))):
                            raise AssertionError('(1-p)**draws<=F(1,2**(8*ell))')
                    affordable = min(K - 1, G // delta + 1)
                    if not ((affordable - 1) * p + 1 <= 4 * a + 4):
                        raise AssertionError('(affordable-1)*p+1<=4*a+4')
                    if not (min(K - 1, T // delta) * p <= 4 * a + 4):
                        raise AssertionError('min(K-1,T//delta)*p<=4*a+4')
                    tested += 1
    print('finite exact gap profiles', tested)


if __name__ == '__main__':
    hazard()
    weights()
