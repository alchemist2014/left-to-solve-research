"""Fixed probabilities and integer bins for the selective return strategy.

Lengths in this module are fractions of a phase cap. For the implementation,
activate the mode just once per phase. All thresholds are exact, including the
two nested floors in the order lottery (paper/selective.tex, Section 5).
"""

from fractions import Fraction
from math import floor

N = 1 << 24
SHIFT_BITS = 29
P = Fraction(739, 1000)
Q = 1 - P
Z = Fraction(98, 100)
RESERVE = Fraction(172, 1000)
SIGMA = (2 * N + 4) // 5

RESTART = 1971728
ENABLE = 13576438
PUBLIC_RESTART = 1890998
PUBLIC_PHASE = 14341212
PUBLIC_ENABLE = 13892500
WEIGHTS = (
    9022,
    8944,
    8863,
    8783,
    8703,
    8624,
    8547,
    8469,
    8384,
    8298,
    8212,
    8124,
    8040,
    7951,
    7869,
    7781,
    7700,
    7613,
    7530,
    7447,
    7362,
    7282,
    7197,
    7118,
    7033,
    6954,
    6871,
    6792,
    6711,
    6630,
    6553,
    6471,
    6395,
    6313,
    6238,
    6156,
    6083,
    6002,
    5928,
    5850,
    5773,
    5698,
    6735,
    7193,
    7094,
    7021,
    6928,
    6846,
    6765,
    6674,
    6601,
    6505,
    6443,
    6334,
    6280,
    6166,
    6102,
    5994,
    5927,
    5829,
    5732,
    5576,
    5416,
    5259,
    5091,
    4948,
    4766,
    4638,
    4453,
    4326,
    4149,
    4019,
    3854,
    3714,
    3559,
    3415,
    3264,
    3116,
    2978,
    2892,
    2857,
    2785,
    2691,
    2525,
    2392,
    2237,
    2096,
    1949,
    1800,
    1663,
    1507,
    1379,
    1217,
    1098,
    936,
    814,
    653,
    530,
    373,
    247,
    385,
    845,
    623,
    366,
    122,
)
THRESHOLDS = tuple(Fraction(7393 + 15 * i, 10000) for i in range(105))


class Rules:
    """Settings for one phase. The letter j refers to a chain order."""

    def __init__(self, enabled):
        self.enabled = enabled
        self.c = Fraction(6655 if enabled else 6538, 10000)
        self.H = Fraction(8700 if enabled else 8906, 10000)
        self.T = 2 * self.c - 1
        self.lam = 2 * self.c - 2 * Q
        self.B = Q + 1 - self.H
        self.split_count = 9217168 if enabled else 9227637
        self.chain_count = 8740930 if enabled else 9009365
        self.A = Fraction(3579 if enabled else 3552, 10000)
        self.reserve = RESERVE if enabled else Fraction(0)
        self.M_H = self._take(self.H) - Fraction(1, N)
        self.L_dagger = 2 * Q - (1 - self.H) / (1 + self.M_H)

    def _take(self, price):
        if not self.lam <= price <= self.H:
            raise ValueError("working price outside the permitted range")
        return (self.c - self.reserve) / (price - self.reserve)

    def bins(self, price):
        """Exclusive endpoints of inner, force, outer on one 32-bit draw."""
        take = floor(N * self._take(price))
        inner = (256 * self.chain_count * (N - take)) // (N - self.chain_count)
        return inner, 256 * take

    def rho(self, price):
        """Numerator on the 24-bit grid for the first chain response."""
        if not self.lam <= price <= self.H:
            raise ValueError("response price outside the permitted range")
        return min(N, floor(N * (self.A - Q) / (1 - price)))
