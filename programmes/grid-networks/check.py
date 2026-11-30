"""Verify the lower-bound certificates for the continuous 5 by 5 grid."""
from fractions import Fraction
from functools import cache
from itertools import product
import json
from pathlib import Path

# Boundary order is counterclockwise in Cartesian coordinates, starting at (1,1).
REGIONS = (
    ((1, 1),), ((2, 1), (3, 1)), ((4, 1),), ((4, 2), (4, 3)),
    ((4, 4),), ((2, 4), (3, 4)), ((1, 4),), ((1, 2), (1, 3)),
    ((2, 2), (2, 3), (3, 2), (3, 3)),
)
THRESHOLD = Fraction(9949, 1000)


@cache
def ordered_trees(first, last):
    if first == last:
        return (first,)
    return tuple((left, right)
                 for split in range(first, last)
                 for left in ordered_trees(first, split)
                 for right in ordered_trees(split + 1, last))


def edge_sides(tree):
    if isinstance(tree, int):
        return [frozenset([tree])]
    left, right = map(edge_sides, tree)
    return left + right + [left[-1] | right[-1]]


def graft_center(tree):
    # The subtree's parent edge is one possible attachment, including the root edge.
    yield tree, 8
    if not isinstance(tree, int):
        left, right = tree
        for tree_with_center in graft_center(left):
            yield tree_with_center, right
        for tree_with_center in graft_center(right):
            yield left, tree_with_center


def canonical_splits(sides, labels):
    return frozenset(frozenset([side, labels - side]) for side in sides
                     if 1 < len(side) < len(labels) - 1)


def equality_shapes():
    # Four pairs of leaves attach to the four branches pictured in the source.
    branches = ((0, 7), (1, 2), (3, 4), (5, 6), (0, 7, 1, 2))
    labels = frozenset(range(8))
    return {canonical_splits([frozenset((shift + sign*i) % 8 for i in branch)
                              for branch in branches], labels)
            for shift in (0, 2, 4, 6) for sign in (-1, 1)}


def certify(tree, certificate, count):
    forces, denominator = certificate
    assert type(denominator) is int and denominator > 0 and len(forces) == count
    assert all(len(f) == 2 and all(type(x) is int for x in f) for f in forces)
    assert tuple(map(sum, zip(*forces))) == (0, 0)
    for side in edge_sides(tree):
        x = sum(forces[i][0] for i in side)
        y = sum(forces[i][1] for i in side)
        assert x*x + y*y <= denominator*denominator
    numerator = sum(min(x*u + y*v for u, v in region)
                    for (x, y), region in zip(forces, REGIONS[:count], strict=True))
    bound = Fraction(numerator, denominator)
    assert bound > THRESHOLD
    return bound


def check_placement():
    # Replace each irrational vertex by a rational point in exactly the same open cell.
    # Exact cell membership of the irrational coordinates is shown in the proof.
    half = Fraction(5, 2)
    sites = [(1, 1), (1, 2), (3, 1), (4, 1),
             (Fraction(5, 4), Fraction(17, 10)), (Fraction(23, 10), Fraction(19, 10))]
    sites += [(5-x, 5-y) for x, y in sites]
    sites.append((half, half))
    cells = list(product(range(5), repeat=2))
    options = {p: [c for c in cells if c[0] <= p[0] <= c[0]+1 and
                                      c[1] <= p[1] <= c[1]+1] for p in sites}
    assert set().union(*map(set, options.values())) == set(cells)
    # Verify distinct representative cells for every site. Every remaining cell
    # may then use any site it contains.
    assigned = {}
    def match(p, visited):
        for c in options[p]:
            if c not in visited:
                visited.add(c)
                if c not in assigned or match(assigned[c], visited):
                    assigned[c] = p
                    return True
        return False
    assert all(match(p, set()) for p in sites) and len(assigned) == len(sites)


def main():
    data = json.loads(Path(__file__).with_name('certificates.json').read_text())
    trees = ordered_trees(1, 7)
    assert len(data['boundary']) == len(trees) == 132
    equality = equality_shapes()
    used, rational, sharp, refined = set(), [], 0, 0
    for i, tree in enumerate(trees):
        shape = canonical_splits(edge_sides(tree), frozenset(range(8)))
        if shape in equality:
            sharp += 1
        elif data['boundary'][i] is not None:
            rational.append(certify(tree, data['boundary'][i], 8))
        else:
            refined += 1
            choices = tuple(graft_center(tree))
            assert len(choices) == 13
            for j, choice in enumerate(choices):
                key = f'{i}/{j}'
                rational.append(certify(choice, data['center'][key], 9))
                used.add(key)
    assert sharp == len(equality) == 4 and refined == 8 and used == set(data['center'])
    # 2 + sqrt(32 + 18 sqrt(3)) < threshold, by squaring positive quantities.
    square_margin = (THRESHOLD-2)**2 - 32
    assert square_margin > 0 and square_margin**2 > 3*18**2
    check_placement()
    print(f'{len(trees)} boundary topologies: {sharp} sharp, {refined} refined.')
    print(f'{len(rational)} rational certificates; minimum = {min(rational)}.')
    print('All 25 cells covered; every distinct constructed vertex has a representative.')


if __name__ == '__main__':
    main()
