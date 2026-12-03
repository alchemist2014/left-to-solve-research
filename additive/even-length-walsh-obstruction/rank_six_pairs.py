"""Count distinct-position pairs on C4^6 in explicit projected multisets."""
from collections import Counter
from itertools import product
import json


def project_teichmuller(degree, middle):
    """Powers of X^q in (Z/4)[X]/(X^degree + X^middle + 1)."""
    q = 2**degree
    one = (1,) + (0,) * (degree - 1)
    vector = one
    representatives = [one]
    for _ in range(q - 1):
        for _ in range(q):
            last = vector[-1]
            following = [0, *vector[:-1]]
            following[0] = -last % 4
            following[middle] = (following[middle] - last) % 4
            vector = following
        representatives.append(tuple(vector))
    assert representatives.pop() == one
    representatives.append((0,) * degree)
    assert len({tuple(v % 2 for v in x) for x in representatives}) == q
    return Counter(x[:6] for x in representatives)


POINTS = list(product(range(4), repeat=6))


def counts(degree, projected, odd_part, sign):
    q = 2**degree
    size = len(POINTS)
    kernel = q*q // size
    r = 2**((degree+1)//2) * odd_part
    numerator = 2*kernel*odd_part*(odd_part-sign)
    assert numerator % q == 0
    background = 4*kernel*odd_part**4 - numerator//q
    excess = {}
    diagonal = Counter()
    minimum = None
    for x in POINTS:
        minus_x = tuple(-v % 4 for v in x)
        correction = -sign * odd_part * (projected[x] + projected[minus_x])
        if all(v % 2 == 0 for v in x):
            correction += 2*odd_part**2 * (q//64)
        if correction:
            excess[x] = correction
        amount = background + correction
        assert amount >= 0
        minimum = amount if minimum is None else min(amount, minimum)
        diagonal[tuple(2*v % 4 for v in x)] += amount
    mass = size*background + sum(excess.values())
    assert mass == r**4
    # Expand convolution of the constant background plus its sparse correction.
    baseline = size*background**2 + 2*background*sum(excess.values())
    local = Counter()
    for x, a in excess.items():
        for y, b in excess.items():
            local[tuple((i+j) % 4 for i,j in zip(x,y))] += a*b
    expected = mass*(mass-1)//(2*size)
    for s in POINTS:
        assert baseline + local[s] - diagonal[s] == 2*expected
    return dict(r=r, mass=mass, odd_part=odd_part, parent_rank=degree,
                minimum_multiplicity=minimum, group_sums=size,
                pairs_at_each_sum=expected)


def main():
    rows = []
    for degree, middle, cases in [(7,1,[(1,1),(15,-1),(17,1)]),
                                  (9,4,[(1,1),(3,-1)])]:
        projected = project_teichmuller(degree, middle)
        rows.extend(counts(degree, projected, m, sign) for m,sign in cases)
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
