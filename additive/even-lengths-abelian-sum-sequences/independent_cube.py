"""Count integral inverse transforms by binary quadratic character sums."""
from collections import Counter
from itertools import combinations, product
from math import gcd
import json


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def binary(mask):
    return tuple((mask >> i) & 1 for i in range(3))


order_two = [binary(j) for j in range(1, 8)]
generators = []
for v in product(range(4), repeat=3):
    conj = tuple((-a) % 4 for a in v)
    if v < conj:
        j = sum((a % 2) << i for i, a in enumerate(v))
        generators.append((v, j-1))
assert len(generators) == 28
width = len(generators)


def bits(indices):
    return sum(1 << i for i, x in enumerate(indices) if x % 2)


def affine_space(equations):
    pivot = {}
    for mask, target in equations:
        while mask:
            i = mask.bit_length()-1
            if i not in pivot:
                pivot[i] = mask, target
                break
            row, rhs = pivot[i]
            mask, target = mask ^ row, target ^ rhs
        else:
            if target:
                return None

    def lift(v, offset):
        for i in sorted(pivot):
            mask, rhs = pivot[i]
            if ((v & mask).bit_count() + offset*rhs) % 2:
                v |= 1 << i
        return v
    return lift(0, 1), [lift(1 << i, 0) for i in range(width) if i not in pivot]


def character_sum(linear, pairs):
    """Eliminate x_i,x_j from (-1)^(x_i x_j + x_i A + x_j B + C)."""
    n = len(linear)
    active = set(range(n))
    factor = 1
    while pairs:
        i, j = next(iter(pairs))
        active.difference_update((i, j))
        A, B = [], []
        for vertex, neighbors in ((i, A), (j, B)):
            for k in active:
                edge = tuple(sorted((vertex, k)))
                if edge in pairs:
                    neighbors.append(k)
                    pairs.remove(edge)
        pairs.remove((i, j))
        factor *= -2 if linear[i] and linear[j] else 2
        if linear[i]:
            for k in B:
                linear[k] ^= 1
        if linear[j]:
            for k in A:
                linear[k] ^= 1
        for k in A:
            for l in B:
                if k == l:
                    linear[k] ^= 1
                else:
                    pairs.symmetric_difference_update([tuple(sorted((k, l)))])
    return 0 if any(linear[i] for i in active) else factor * 2**len(active)


def count(e, r):
    signs = [(e >> j) & 1 for j in range(7)]
    equations = []
    quadratics = []
    divisor = gcd(4*r, 64)
    modulus = 64 // divisor
    assert modulus in (1, 2, 4)
    for zmask in range(8):
        z = binary(zmask)
        base_pair = r*r * sum((-1)**(signs[j]+dot(char, z))
                              for j, char in enumerate(order_two))
        reference = None
        for umask in range(8):
            x = tuple(a + 2*b for a, b in zip(z, binary(umask)))
            c = [(1, 0, -1, 0)[(dot(v, x)+signs[j]) % 4]
                 for v, j in generators]
            base = r**4 + base_pair + 2*r*sum(c)
            if base % divisor:
                return 0
            if modulus == 1:
                continue
            signs_row = [j * (4*r//divisor) for j in c]
            rhs = base//divisor
            if modulus == 2 or reference is None:
                equations.append((bits(signs_row), rhs % 2))
            if modulus == 4:
                if reference is None:
                    reference = signs_row, rhs
                    quadratics.append((bits(j < 0 for j in signs_row),
                                       bits(j != 0 for j in signs_row), rhs))
                else:
                    prior, old_rhs = reference
                    if (rhs-old_rhs) % 2:
                        return 0
                    diff = [(a-b)//2 for a, b in zip(signs_row, prior)]
                    equations.append((bits(diff), ((rhs-old_rhs)//2) % 2))
    solution = affine_space(equations)
    if solution is None:
        return 0
    origin, basis = solution
    if modulus != 4:
        return 2**len(basis)

    # For all r=4 (mod 8), a coefficient is +u or -u, u odd.
    unit = (4*r//divisor) % 4
    def residual(v):
        arr = []
        for neg, nonzero, rhs in quadratics:
            row_prod = unit*((nonzero & v).bit_count()-2*(neg & v).bit_count())
            assert (row_prod-rhs) % 2 == 0
            arr.append((row_prod-rhs)//2)
        return bits(arr)

    constant = residual(origin)
    linear = [constant ^ residual(origin ^ v) for v in basis]
    pairs = {(i, j): residual(origin ^ vi ^ basis[j]) ^ constant ^ linear[i] ^ linear[j]
             for i, vi in enumerate(basis) for j in range(i)}
    total = 0
    for character in range(1 << len(quadratics)):
        l = [(x & character).bit_count() % 2 for x in linear]
        p = {(j, i) for (i, j), x in pairs.items() if (x & character).bit_count() % 2}
        sign = (-1)**((constant & character).bit_count() % 2)
        total += sign * character_sum(l, p)
    result, remainder = divmod(total, 1 << len(quadratics))
    assert not remainder
    return result


def check_small_quadratics():
    for n in range(5):
        edges = list(combinations(range(n), 2))
        for linear in product((0, 1), repeat=n):
            for which in range(1 << len(edges)):
                pairs = {pair for i, pair in enumerate(edges) if (which >> i) & 1}
                direct = sum((-1)**(dot(linear, x)+sum(x[i]*x[j] for i, j in pairs))
                             for x in product((0, 1), repeat=n))
                assert character_sum(list(linear), set(pairs)) == direct


if __name__ == "__main__":
    check_small_quadratics()
    out = []
    for r in (4, 8, 12, 16):
        counts = Counter(count(e, r) for e in range(128))
        total = sum(k*v for k, v in counts.items())
        out.append(dict(r=r, counts_by_lower_phase=dict(sorted(counts.items())), total=total))
    print(json.dumps(out, indent=2))
