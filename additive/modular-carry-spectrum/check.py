"""Exact finite transition tests for a discounted carry potential."""
from functools import lru_cache
from math import ceil, cos, gcd, isqrt, log, pi, sin
from fractions import Fraction
import json


def check(q):
    lifts = isqrt(q) | 1
    bound = q * lifts
    b = max(2 * lifts, ceil(q / log(q)))
    theta = pi / (q + 2 * b)
    # Only the choice of this integer witness uses floating point.
    size = 10 ** 9
    potential = [round(size * sin((b + r) * theta)) for r in range(q)]
    potential[0] = round(potential[1] / cos(theta))
    denominator = 4 * (q + 2 * b) ** 2
    disc = Fraction(denominator + 1, denominator)
    max_time = bound.bit_length() + 1
    common = disc.denominator ** max_time
    factors = [disc.numerator ** j * disc.denominator ** (max_time - j)
               for j in range(max_time + 1)]
    @lru_cache(None)
    def waiting(c):
        """Cost of this odd update, then all following deterministic halvings."""
        return 1 + ((abs(c) & -abs(c)).bit_length() - 1) if c else 1

    states = transitions = 0
    worst = Fraction(0)
    for phase in range(1, q):
        if gcd(phase, q) != 1:
            continue
        choices = range(-bound, bound + 1, 2)
        choices = [u for u in choices if (phase * u) % q == 1]
        assert len(choices) == lifts
        for c in range(-bound, bound + 1, 2):
            r = (phase * c) % q
            total = 0
            for sign in (-1, 1):
                for u in choices:
                    v = (c + sign * u) // 2
                    if v:
                        time = waiting(v)
                        after = (phase * pow(2, time, q) * (v // 2 ** (time - 1))) % q
                        assert after == (r + sign) % q
                        total += factors[time] * potential[after]
            scale = 2 * lifts * common * potential[r]
            assert total < scale, (q, phase, c)
            if total * worst.denominator > scale * worst.numerator:
                worst = Fraction(total, scale)
            states += 1
            transitions += 2 * lifts
    return dict(q=q, lifts=lifts, padding=b, states=states, transitions=transitions,
                discount=str(disc), exact_maximum_ratio=str(worst))


if __name__ == '__main__':
    print(json.dumps([check(q) for q in (7, 9, 11, 15, 17, 21, 25, 31)], indent=2))
