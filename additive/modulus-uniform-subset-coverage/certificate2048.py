"""A finite certificate applying simultaneously to all N at least 2^2048."""
from fractions import Fraction
from math import isqrt, prod
import json


def small_primes(limit):
    return [p for p in range(2, limit+1)
            if all(p % k for k in range(2, isqrt(p)+1))]


def terminal_envelope(q, start, stop):
    # Column endpoints omit zero. Rows index the current carry −q,...,q.
    live = [k for k in range(-q, q+1) if k]
    rows = [[int(c == k) for k in live] for c in range(-q, q+1)]
    for i in reversed(range(start, stop)):
        lifts = [u for u in range(-q, q+1, 2) if pow(2, i, q)*u % q == 1]
        assert len(lifts) == 1
        u = lifts[0]
        previous = []
        for c in range(-q, q+1):
            if c % 2:
                left = rows[(c-u)//2+q]
                right = rows[(c+u)//2+q]
                previous.append([a+b for a, b in zip(left, right)])
            else:
                previous.append([2*a for a in rows[c//2+q]])
        rows = previous
    return Fraction(sum(max(column) for column in zip(*rows)), 2**(stop-start))


def certificate():
    n, q, H, burn = 2048, 19, 64, 12
    P, J, L = 2**n, 2**24, n-H
    primes = small_primes(1500)
    assert prod(primes[:234]) > 16*P
    tail = sum(Fraction(1, p) for p in primes[8:233])
    assert tail < Fraction(4, 5)
    assert Fraction(J, 45) > 234 * 256
    assert H*(q-1) < 2**burn
    bad = terminal_envelope(q, burn, L)
    A0 = q*2**L + H*(q-1)
    lost = bad + Fraction(4*A0+2, P)
    radius = max(Fraction(1, q)+Fraction(q*J, 2**H),
                 Fraction(1, 2*q)+Fraction(q*J, P), Fraction(1,32))
    assert lost < Fraction(4, 10**7)
    assert radius < Fraction(5264, 100000)
    return dict(n=n, low_bits=L, high_bits=H, burn=burn, q=q,
                first_234_primes_product_bits=prod(primes[:234]).bit_length(),
                exact_raw_envelope=str(bad),
                ceil_projected_loss_per_trillion=-(-lost.numerator*10**12//lost.denominator),
                ceil_radius_per_billion=-(-radius.numerator*10**9//radius.denominator),
                modulus_range="all integers N >= 2^2048")


if __name__ == '__main__':
    print(json.dumps(certificate(), indent=2))
