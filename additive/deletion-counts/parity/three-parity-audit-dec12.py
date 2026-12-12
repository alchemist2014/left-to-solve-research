"""Try to realize a common omission, with doubled marks in [-31, 31].

For each odd radius R and odd p < q < r in [-R,R], require q > 0 and
exclude opposite labels. The hypothesis and the extrema argument put
both -R and R in the set. All three rows omit -R. For any other present
mark require at least two partners. Exterior marks use all three rows,
and core marks cannot use all three. Two implications derived from the
difference cap are imposed below. Actual difference multiplicities,
cardinalities, and even the presence of the three diagonals are relaxed.
"""
from collections import Counter
from itertools import combinations
import json


def solve(radius, labels, use_cap_implications=True):
    # Label t is a centered sum in undoubled coordinates. In doubled
    # coordinates, its partner map is y -> 2*t-y.
    marks = range(-radius, radius + 1, 2)
    variables = {y: index for index, y in enumerate(marks, 2)}
    clauses = set()

    def present(y):
        return variables.get(y, 1)  # Literal 1 is identically false.

    def require(*literals):
        clause = set(literals)
        clause.discard(1)
        if -1 in clause or any(-literal in clause for literal in clause):
            return
        clauses.add(tuple(sorted(clause)))

    require(present(-radius))
    require(present(radius))
    for t in labels:
        require(-present(2*t + radius))

    for y in marks:
        point = present(y)
        mate = present(-y)
        partners = [present(2*t - y) for t in labels]
        if y != -radius:
            for first, second in combinations(partners, 2):
                require(-point, first, second)
        for partner in partners:
            require(-point, mate, partner)
        require(-point, -mate, *(-partner for partner in partners))

        if use_cap_implications:
            for t in labels:
                # An exterior mark has no translate by an excessive label.
                require(-point, -present(y + 2*t), mate)
            for i, j in combinations(labels, 2):
                # Common omission saturates the positive difference j-i.
                require(-point, -present(y + 2*(j-i)), present(2*i-y))

    branches = 0

    def satisfiable(remaining):
        nonlocal branches
        while remaining:
            if any(not clause for clause in remaining):
                return False
            units = {clause[0] for clause in remaining if len(clause) == 1}
            if not units:
                branches += 1
                pivot = min(remaining, key=len)[0]
                return (satisfiable(remaining + [(pivot,)])
                        or satisfiable(remaining + [(-pivot,)]))
            if any(-unit in units for unit in units):
                return False
            remaining = [
                tuple(lit for lit in clause if -lit not in units)
                for clause in remaining if not any(lit in units for lit in clause)
            ]
        return True

    result = satisfiable(list(clauses))
    return result, branches


def main():
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    # Removing the two cap-derived implications makes this local instance feasible.
    assert solve(11, (-5, 1, 3), use_cap_implications=False)[0]
    counts = Counter()
    first = None
    for radius in range(1, 32, 2):
        for labels in combinations(range(-radius, radius + 1, 2), 3):
            if labels[1] <= 0 or any(-t in labels for t in labels):
                continue
            possible, branches = solve(radius, labels)
            counts["tested"] += 1
            counts["sat" if possible else "unsat"] += 1
            counts["branch_nodes"] += branches
            if possible and first is None:
                first = [radius, labels]
    print(json.dumps(dict(doubled_radius_max=31, relaxed_positive_control=True,
                          **counts, first_possibility=first), indent=2))


if __name__ == "__main__":
    main()
