"""Closed interval and unrestricted small-rank checks of the shift-nine radius."""
import json
from fractions import Fraction as Q


def safe_intervals(bound, length):
    """All centered starting magnitudes staying safe for length coins."""
    intervals = [(Q(0), bound)]
    for _ in range(1, length):
        new = []
        for lo, hi in intervals:
            for a, b in [(lo / 2, hi / 2), ((1 - hi) / 2, (1 - lo) / 2)]:
                if a <= bound:
                    new.append((a, min(b, bound)))
        intervals = sorted(new)
    return intervals


def small_rank(n):
    N = 2**n + 9
    mask = (1 << N) - 1
    best = N
    count = 0
    def visit(lo, left, sums):
        nonlocal best, count
        for x in range(lo, N // 2 - left + 2):
            trans = ((sums << x) | (sums >> (N - x))) & mask
            if sums & trans:
                continue
            if left == 1:
                count += 1
                best = min(x, best)
            else:
                visit(x + 1, left - 1, sums | trans)
    visit(1, n, 1)
    return {'exact_signed_systems': count, 'minimum': best}


def sign_on_ray(a, b, start):
    return a >= 0 and a * start + b >= 0


def main():
    cap = Q(11, 32)
    safe = safe_intervals(cap, 4)
    # If either previous block folded at a nonterminal index, the next
    # start z would have 5/16 <= distance(3z,Z) <= 3/8.
    bad = [(Q(5, 16), Q(3, 8)), (Q(5, 8), Q(11, 16))]
    for lo, hi in safe:
        for shift in range(-1, 3):
            for a, b in bad:
                assert 3 * hi < a + shift or 3 * lo > b + shift
    # The remaining strict-bound candidate has lambda=(25P+224)/96.
    # For each valuation-one head b, prove b*lambda lies strictly between
    # j*N+T and (j+1)*N-T, at all P>=256, using exact affine coefficients.
    unit_heads = {}
    for b in (2, 6, 10, 14):
        for j in range(5):
            left_a, left_b = 25*b-96*j-33, 224*b-864*j-288
            right_a, right_b = 96*(j+1)-33-25*b, 864*(j+1)-288-224*b
            if (sign_on_ray(left_a, left_b-1, 256)
                and sign_on_ray(right_a, right_b-1, 256)):
                unit_heads[b] = j
        assert b in unit_heads
    print(json.dumps({'four_step_intervals':[[str(x), str(y)] for x,y in safe],
                      'forbidden_interval_intersections':0,'strict_affine_bounds':unit_heads,
                      'unrestricted':{n:small_rank(n) for n in range(2,7)}},indent=2))


if __name__ == '__main__':
    main()
