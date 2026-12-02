"""Exact forward certificate, including arithmetic for every modulus N >= 2^2048."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import prod
import json

Q = 19
RANK = 2048
HIGH = 64
LOW = RANK - HIGH
WARMUP = 12
SPAN = 2 ** RANK
UNIT_INTERVAL = 2 ** 24


def decimal_value(ratio):
    with localcontext() as context:
        context.prec = 20
        return str(Decimal(ratio.numerator) / Decimal(ratio.denominator))


def exact_lift(bit):
    choices = [u for u in range(-Q, Q + 1, 2) if (u * pow(2, bit, Q)) % Q == 1]
    assert len(choices) == 1
    return choices[0]


def upper_endpoint_mass():
    lifts = [exact_lift(i) for i in range(LOW)]
    # Bound all high-edit carries, independently of which upper words collide.
    start_cap = HIGH * (Q - 1)
    for w in lifts[:WARMUP]:
        start_cap = (start_cap + abs(w)) // 2
    assert start_cap <= Q
    # Each vector follows one start. One step counts paths for both input bits.
    maxima = [0] * (2 * Q + 1)
    for initial in range(-Q, Q + 1):
        paths = {initial: 1}
        for w in lifts[WARMUP:]:
            fresh = {}
            for x, count in paths.items():
                if x % 2:
                    endpoints = ((x - w) // 2, (x + w) // 2)
                else:
                    endpoints = (x // 2, x // 2)
                for k in endpoints:
                    fresh[k] = fresh.get(k, 0) + count
            paths = fresh
        assert sum(paths.values()) == 2 ** (LOW - WARMUP)
        for k, count in paths.items():
            assert -Q <= k <= Q
            maxima[k + Q] = max(maxima[k + Q], count)
    maxima[Q] = 0
    return Fraction(sum(maxima), 2 ** (LOW - WARMUP)), start_cap


def sieve_certificate():
    primes = []
    x = 2
    while len(primes) < 234:
        if all(x % p for p in primes if p*p <= x):
            primes.append(x)
        x += 1
    primorial = prod(primes)
    assert primorial > 16 * SPAN
    density = prod(Fraction(p - 1, p) for p in primes[:8])
    reciprocal = sum(Fraction(1, p) for p in primes[8:233])
    assert density > Fraction(1, 9) and reciprocal < Fraction(4, 5)
    assert Fraction(UNIT_INTERVAL, 45) > 234 * 256
    return {"234th_prime": primes[-1], "primorial_bits": primorial.bit_length(),
            "first_eight_density": str(density), "reciprocal_tail": decimal_value(reciprocal)}


def main():
    endpoint, cap = upper_endpoint_mass()
    a0 = Q * 2 ** LOW + HIGH * (Q - 1)
    extra_loss = Fraction(2 * (2*a0 + 1), SPAN)
    loss = endpoint + extra_loss
    low_radius = Fraction(1, Q) + Fraction(Q * UNIT_INTERVAL, 2 ** HIGH)
    high_radius = Fraction(1, 2*Q) + Fraction(Q * UNIT_INTERVAL, SPAN)
    assert max(low_radius, high_radius, Fraction(1, 32)) < Fraction(5264, 100000)
    assert loss < Fraction(1, 10 ** 6)
    print(json.dumps({"sieve": sieve_certificate(), "warmup_carry_cap": cap,
                      "carry_endpoint_exact": str(endpoint), "carry_endpoint": decimal_value(endpoint),
                      "projected_extra_loss": decimal_value(extra_loss),
                      "upper_total_loss": decimal_value(loss),
                      "upper_radius_fraction": decimal_value(max(low_radius, high_radius))},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
