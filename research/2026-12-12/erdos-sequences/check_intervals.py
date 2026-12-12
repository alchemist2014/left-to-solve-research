"""Exact finite checks of affine lifting, branching and interval Fourier inversion.

Only integer arithmetic is used. The asymptotic inequalities still need the proof
in AVERAGED.md and the separate certificates in check.py and averaged.py.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def masks(p, depth, d, rng):
    """Five seeded examples and all possible ternary pairs at each position."""
    for _ in range(5):
        yield tuple(tuple(rng.sample(range(p), d)) for _ in range(depth))
    if p == 3:
        yield from product(((0, 1), (0, 2), (1, 2)), repeat=depth)


def inverse_table(initial, base, scale, period):
    modulus = scale * period
    bottom = initial % scale
    inverse = {}
    for r in range(period):
        residue = initial * pow(base, r, modulus) % modulus
        if residue % scale != bottom:
            raise ArithmeticError("bottom residue moved")
        inverse[(residue - bottom) // scale] = r
    if len(inverse) != period:
        raise ArithmeticError("not a bijection")
    return inverse


def check_lifts(p, s, v, d, initial, base, blocks, inverse):
    k = (v + 1) // 2
    ell = v - k
    scale, low, high = p**s, p**k, p**ell
    z = (pow(base, low, scale * low * high) - 1) // (scale * low)
    slopes = {}
    for block in blocks:
        upper, lower = divmod(block, low)
        slope = pow(z * (initial % scale + scale * lower), -1, high)
        slopes[lower] = slope
        if (inverse[lower] + low * slope * upper - inverse[block]) % (low * high):
            raise ArithmeticError("affine lift")
    # Multiplication by a frequency prime to p merely permutes the children.
    for j in range(ell):
        parents = defaultdict(Counter)
        for slope in slopes.values():
            parents[slope % p**j][slope % p**(j + 1)] += 1
        for children in parents.values():
            if len(children) != (1 if j < s else d) or len(set(children.values())) != 1:
                raise ArithmeticError("unequal slope branches")


def interval_sum(exponents, length, q):
    """Sum the characters at all q frequencies by orthogonality, without smoothing."""
    return q * sum((length + q - 1 - (r % q)) // q for r in exponents)


def check_pattern(p, g, h, n0, a, c, s, digits, length, initial, base, tables):
    depth, d = len(digits), len(digits[0])
    period, scale = p**depth, p**s
    modulus = period * scale
    direct = 0
    for r in range(length):
        n = n0 + h * (c + (p - 1) * r)
        block = (a * pow(g, n, modulus) % modulus) // scale
        direct += all((block // p**j) % p in ds for j, ds in enumerate(digits))

    full = [sum(x * p**j for j, x in enumerate(xs)) for xs in product(*digits)]
    exponents = [tables[depth][x] for x in full]
    inversion = d**depth * length  # Zero frequency before division by the period.
    for v in range(1, depth + 1):
        q = p**v
        blocks = {x % q for x in full}
        inverse = tables[v]
        reduced = [inverse[x] for x in blocks]
        copies = d**(depth - v)
        if Counter(r % q for r in exponents) != {r: copies for r in reduced}:
            raise ArithmeticError("conductor compatibility")
        check_lifts(p, s, v, d, initial, base, blocks, inverse)
        # Subtraction discards the frequencies divisible by p at this conductor.
        inversion += copies * (interval_sum(reduced, length, q)
                               - interval_sum(reduced, length, q // p))
    if inversion != period * direct:
        raise ArithmeticError(("interval inversion", direct, inversion, period))


def verify(p, g, depth, h, n0, a, d, rng):
    s = 1
    while pow(g, p - 1, p**(s + 1)) == 1:
        s += 1
    modulus = p**(s + depth)
    base = pow(g, h * (p - 1), modulus)
    patterns = list(masks(p, depth, d, rng))
    for c in range(p - 1):
        initial = a * pow(g, n0 + h * c, modulus) % modulus
        tables = {v: inverse_table(initial, base, p**s, p**v) for v in range(1, depth + 1)}
        length = len(range(c, rng.randint(2, p**depth), p - 1))
        for digits in patterns:
            check_pattern(p, g, h, n0, a, c, s, digits, length, initial, base, tables)
    cases = len(patterns) * (p - 1)
    print(f"p={p} g={g} s={s} depth={depth} step={h} digits={d} cases={cases}")
    return cases, cases * (p**depth - 1)


if __name__ == "__main__":
    generator = Random(74105)
    total = frequencies = 0
    for parameters in ((3, 2, 5, 19, 24, 31, 2), (3, 8, 5, 2, 71, 11, 2),
                       (3, 80, 5, 23, 19, 7, 2), (5, 2, 4, 12, 43, 17, 2),
                       (5, 7, 4, 21, 1, 89, 3), (7, 6, 3, 32, 88, 99, 4)):
        count, terms = verify(*parameters, generator)
        total += count
        frequencies += terms
    print(f"Passed {total} interval cases covering {frequencies} grouped nonzero frequencies.")
