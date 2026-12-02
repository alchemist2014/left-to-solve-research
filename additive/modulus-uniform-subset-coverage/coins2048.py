"""Emit the certified 2,048 positive coins, in bit order, one per line."""
from argparse import ArgumentParser
from math import gcd
import sys

NCOINS = 2048
P = 1 << NCOINS
Q = 19
L = 1984


def centered(x, modulus):
    r = x % modulus
    return min(r, modulus-r)


def coins(modulus):
    if modulus < P:
        raise ValueError("This finite certificate requires N >= 2^2048.")
    if modulus > 16*P:
        return [1 << i for i in range(NCOINS)]
    unit = (modulus+Q-1)//Q
    anchor = unit
    while gcd(unit, modulus) != 1:
        unit += 1
    assert unit-anchor < 2**24
    values = []
    for i in range(L):
        lifts = [u for u in range(-Q, Q+1, 2) if pow(2, i, Q)*u % Q == 1]
        assert len(lifts) == 1
        values.append(centered(unit*(lifts[0] << i), modulus))
    for i in range(L, NCOINS):
        values.append(min(centered(unit*((1 << i)+e), modulus) for e in range(Q)))
    assert len(set(values)) == NCOINS and min(values) > 0
    assert max(values)*100000 < modulus*5264
    return values


if __name__ == '__main__':
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--offset", type=int, default=1, help="nonnegative amount added to 2^2048")
    group.add_argument("--modulus", type=int, help="decimal value of N")
    args = parser.parse_args()
    modulus = args.modulus if args.modulus is not None else P+args.offset
    for value in coins(modulus):
        print(value)
