"""Exact support bound and inductive replacement proof for 3-free totients."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt, prod

LIMIT = 53
HIGH = {4: 17, 8: 257, 16: 65537}


def cost(p):
    """The exponent of two in p - 1 for p an odd prime."""
    return ((p - 1) & (1 - p)).bit_length() - 1


@cache
def eligible(p):
    """A positive answer requires full trial division."""
    if not (5 <= p <= 10**12 and p % 6 == 5):
        return False
    if pow(2, p - 1, p) != 1:
        return False
    return all(p % q for q in range(3, isqrt(p) + 1, 2))


def support_bound():
    best = [Fraction(1)] * (LIMIT + 1)
    cheap = 0
    p = 5
    while cheap < LIMIT:
        if eligible(p):
            c = cost(p)
            cheap += c == 1
            factor = Fraction(p, p - 1)
            for n in range(LIMIT, c - 1, -1):
                best[n] = max(best[n], best[n - c] * factor)
        p += 6
    if p >= 10**12 or best[-1] >= Fraction(65535, 32768):
        raise ArithmeticError("Support estimate failed")
    print("Largest prime used", p - 6)
    print("Maximum ratio", best[-1])


def phi(factors):
    return prod((p - 1) * p**(e - 1) for p, e in factors.items())


def requirements(r):
    return {5: 2, **{p: 2 for w, p in HIGH.items() if w <= r}}


def subsets(primes):
    for size in range(4):
        yield from combinations(primes, size)


def augment(factors, odd):
    """Try absorbing part of the removed odd totient into retained primes."""
    choices = [factors]
    for p in factors:
        current = choices[:]
        while odd % p == 0:
            odd //= p
            current = [x | {p: x[p] + 1} for x in current]
            choices.extend(current)
    return choices


def tentative(known):
    """Only a search heuristic. Every successful replacement is checked below."""
    simple = [p for p in known if known[p] == 1]
    repeated = [p for p in known if known[p] >= 2 and p != 5]
    for drop in subsets(simple):
        old = {p: known[p] for p in known if p not in drop}
        odd = prod((p - 1) >> cost(p) for p in drop)
        if odd > 10**7:
            continue
        for base in augment(old, odd):
            for reduce in subsets(repeated):
                new = base | {p: base[p] - 1 for p in reduce}
                for z in range(known[5]):
                    yield new | {5: base[5] - z}
                if known[5] < 4 and base[5] == known[5]:
                    yield {p: new[p] for p in new if p != 5}


def forced(r, known):
    target = (1 << r) * phi(known)
    scalable = {p for p, e in known.items() if e >= (4 if p == 5 else 2)}
    for new in tentative(known):
        if not scalable <= new.keys() or min(new.values(), default=1) < 1:
            raise ArithmeticError("Lost a scalable prime or an invalid exponent")
        if not new.keys() <= known.keys():
            raise ArithmeticError("Unexpected prime")
        q, rem = divmod(target, phi(new))
        if rem:
            continue
        for g in range(max(2, r)):
            if g and not (g == 1 and 5 not in new):
                if g >= r or any(new.get(p, 0) < e for p, e in requirements(g).items()):
                    break
            if q % (2 << g):
                break
            p = 1 + (q >> g)
            if p not in known and eligible(p):
                if target != (1 << g) * phi(new | {p: 1}):
                    raise ArithmeticError("Totient mismatch")
                yield p


def prove(r, known, pending, counts):
    counts["nodes"] += 1
    required = set(pending)
    left = LIMIT - r - sum(map(cost, known.keys() | required))
    for p in forced(r, known):
        if p not in required:
            required.add(p)
            left -= cost(p)
            if left < 0:
                counts["leaves"] += 1
                return
    if not required:
        raise ArithmeticError(("Open branch", r, known))
    p = min(required, key=lambda q: (-cost(q), q))
    for e in (1, 2):
        prove(r, known | {p: e}, required - {p}, counts)


def main():
    support_bound()
    counts = Counter()
    max_r = max(r for r in range(1, LIMIT + 1) if r + sum(map(cost, requirements(r))) <= LIMIT)
    for r in range(1, max_r + 1):
        start = counts["nodes"]
        for e in (2, 3, 4):
            counts["roots"] += 1
            prove(r, requirements(r) | {5: e}, set(), counts)
        print("r", r, "nodes", counts["nodes"] - start)
    print(dict(counts))


if __name__ == "__main__":
    main()
