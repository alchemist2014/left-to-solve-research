"""Compute the exact radius at a specified rank by a descending parent search."""

import argparse
from math import gcd


def word_value(value, digit_count, radix):
    result = 0
    for bit in format(value, f"0{digit_count}b"):
        result = radix * result + int(bit)
    return result


def is_leader(value, degree, modulus):
    point = value
    for _ in range(1, degree):
        point = 2 * point % modulus
        if min(point, modulus - point) < value:
            return False
    return True


def radius(n):
    if n < 1:
        raise ValueError("rank must be positive")
    h = n & -n
    d = n // h
    b = 1 << h
    modulus = (1 << n) + 1
    q = (1 << d) + 1
    block = int("".join(str(j.bit_count() % 2) for j in range(h)), 2)
    if d == 1:
        return block + 1, 1, 1
    rank = 1  # The largest parent is ineligible.
    for a in range(((1 << (d - 1)) - 1) // 3, 0, -2):
        if not is_leader(a, d, q):
            continue
        rank += 1
        g = 1 + (b - 1) * word_value(a - 1, d, b)
        if gcd(g, modulus) != 1:
            continue
        centered = (q - a) // 2
        lift = (1 + block * ((modulus - 2) // (b - 1))
                + (b - 1 - 2 * block) * word_value(centered - 1, d, b))
        return lift, a, rank
    raise ArithmeticError("the final candidate 1 must be a unit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    if args.n < 1:
        parser.error("rank must be positive")
    answer, leader, depth = radius(args.n)
    print(f"radius = {answer}\nodd-degree leader = {leader}\nparent rank = {depth}")
