"""Exact real-prefix search. Standard library, Python 3.10+.

Count order types only through the last mark, with multiplicities at
every sum including doubles. The cap also applies above the last mark.
The shape of the order above the cutoff is deliberately left open.

Marks are integer linear forms on a relatively open homogeneous cone,
in independent positive coordinates after removing any equalities.
Scale by the first positive mark to recover the normalization. Any
additional accidental ties can be avoided simultaneously, since finitely
many proper hyperplanes cannot cover an open cone. Thus only identical
unprocessed forms need a cap check. The cursor has consumed all sums up
to its own value. New positive-positive sums are strictly later than
the new mark, so no extension changes any consumed multiplicity.

By default every signature is checked via a rational example. K above
five omits the full trace to limit memory. Exhaustion certifies a bound
only for a run that returns normally.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def direct(marks):
    """Return the exact (cost, order signature), or None if the cap fails."""
    assert marks[0] == 0 and all(a < b for a, b in zip(marks, marks[1:]))
    events = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(marks)), 2):
        events[marks[i]+marks[j]].append((i, j))
    if any(len(x) > 2 for x in events.values()):
        return None
    order = tuple(tuple(v) for t, v in sorted(events.items()) if t <= marks[-1])
    return sum(len(a) == 1 for a in order), order


def tests():
    assert direct([0, 1])[0] == 2
    assert direct([0, 1, 2, 3, 5, 7])[0] == 2
    assert direct([0, 1, 2, 3, 5, 7, 9]) is None
    assert direct([0, 1, 3])[0] == 4
    assert direct([0, 2, 3])[0] == 3
    assert feasible(((1, -1), (-1, 2)))
    assert not feasible(((1, -1), (-1, 1)))
    assert not feasible(((1, -1, 0), (0, 1, -1), (-1, 0, 1)))
    assert feasible(((1, -1, 0), (0, 1, -1), (-1, 0, 2)))
    summary = Search(3, trace=True)
    summary.run()
    assert summary.profile(2) == {i: 1 for i in range(2, 7)}


def test_subsets(search, bound):
    """Check every integer subset containing zero and at least one other mark."""
    checked = 0
    for mask in range(1, 1 << bound):
        marks = (0,) + tuple(i+1 for i in range(bound) if mask >> i & 1)
        counts = Counter(x+y for x, y in combinations_with_replacement(marks, 2))
        if max(counts.values()) > 2:
            continue
        cost = sum(v == 1 for t, v in counts.items() if t <= marks[-1])
        if cost <= search.K:
            assert direct(marks) in search.signatures
            checked += 1
    print(f"Matched {checked} eligible integer subsets of [0,{bound}] at K={search.K}.")


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def omit(x, j):
    return x[:j] + x[j+1:]


@lru_cache(50000)
def simplify(row):
    if max(row) <= 0:
        return None
    if min(row) >= 0:
        return ()
    g = gcd(*row)
    return row if g == 1 else tuple(x//g for x in row)


def constraints(rows):
    """Canonical strict homogeneous rows. Coordinates are implicitly positive."""
    out = set()
    for row in rows:
        r = simplify(row)
        if r is None:
            return None
        if r:
            out.add(r)
    return tuple(sorted(out))


def eliminate(rows):
    """Fourier-Motzkin on the variable producing the fewest comparisons."""
    def cost(j):
        return (1+sum(r[j] > 0 for r in rows))*sum(r[j] < 0 for r in rows)
    j = min(range(len(rows[0])), key=cost)
    lower = [r for r in rows if r[j] > 0]
    upper = [r for r in rows if r[j] < 0]
    rest = [omit(r, j) for r in rows if not r[j]]
    for x in upper:
        rest.append(omit(x, j))  # positive coordinate below the upper bound
        for y in lower:
            rest.append(omit(tuple(y[j]*a-x[j]*b for a, b in zip(x, y)), j))
    return j, constraints(rest)


@lru_cache(40000)
def feasible(rows):
    if rows is None:
        return False
    if not rows:
        return True
    if len(rows[0]) == 2:
        # Comparisons of lower/upper bounds on x_2/x_1.
        return all(a*d > b*c for a, b in rows if b < 0 for c, d in rows if d > 0)
    return feasible(eliminate(rows)[1])


def point(rows, dim):
    """Back-substitute an interior integer point, up to scale."""
    if not rows:
        return (1,)*dim
    j, rest = eliminate(rows)
    base = point(rest, dim-1)
    values = [(Fraction(-dot(omit(r, j), base), r[j]), r[j]) for r in rows if r[j]]
    lo = max([Fraction(0)]+[x for x, y in values if y > 0])
    hi = min((x for x, y in values if y < 0), default=lo+2)
    assert lo < hi
    x = (lo+hi)/2
    base = tuple(a*x.denominator for a in base)
    return base[:j]+(x.numerator,)+base[j:]


def witness(marks, rows):
    dim = len(marks[0])
    base = point(rows, dim)
    values = [dot(r, base) for r in marks]
    if direct(values) is None:
        # Lexicographic perturbation breaks all accidental ties of sums.
        # Include each linear coefficient as a lower-order digit.
        radix = 1+4*max(abs(x) for row in marks for x in row)
        for j in range(dim):
            values = [a*radix+r[j] for a, r in zip(values, marks)]
    g = gcd(*values)
    return tuple(x//g for x in values)


def section(equality, marks, rows):
    """Impose equality = 0 and remove one variable by exact substitution."""
    j = max(i for i, x in enumerate(equality) if x)
    if not j:
        return None
    if equality[j] < 0:
        equality = tuple(-x for x in equality)
    den = equality[j]
    num = tuple(-x for x in omit(equality, j))

    def transform(r):
        return tuple(den*x+r[j]*y for x, y in zip(omit(r, j), num))

    reduced = constraints([num]+[transform(r) for r in rows])
    if not feasible(reduced):
        return None
    projected = tuple(transform(r) for r in marks)
    g = gcd(*(x for r in projected for x in r))
    if g > 1:
        projected = tuple(tuple(x//g for x in r) for r in projected)
    return projected, reduced


def cap(marks, heads):
    """Exact cap on all unprocessed sums for a generic point of the cone."""
    count = {}
    for i, lo in enumerate(heads, 1):
        for y in marks[lo:]:
            r = add(marks[i], y)
            v = count.get(r, 0)
            if v == 2:
                return False
            count[r] = v+1
    return True


def frontier(marks, heads):
    """An increasing sum table. Only the undominated row heads can be next."""
    result = defaultdict(list)
    last = len(marks)
    for i, j in enumerate(heads, 1):
        if j < last:
            result[add(marks[i], marks[j])].append((i, j))
            last = j
    return result


def choices(marks, rows, candidates):
    """Unique minima, then pairs of minima tied on a proper hyperplane."""
    winners = []
    for val, cells in candidates.items():
        extras = tuple(sub(x, val) for x in candidates if x != val)
        cone = constraints(rows+extras)
        if feasible(cone):
            winners.append((val, cells, cone))
    if len(winners) == 1:
        # Any competing equality in the open cone would also allow a
        # strict improvement on one side, hence another possible winner.
        yield marks, rows, winners[0][1]
        return
    assert winners or not candidates
    for _, cells, cone in winners:
        yield marks, cone, cells
    # A permissible tie involves exactly two cells. Perturbing towards either
    # one makes it a strict winner, so both must appear in the preceding list.
    single = [(v, c) for v, c, _ in winners if len(c) == 1]
    for (v, c), (w, f) in combinations(single, 2):
        extras = tuple(sub(x, v) for x in candidates if x != v and x != w)
        cut = section(sub(v, w), marks, rows+extras)
        if cut is not None:
            yield cut[0], cut[1], sorted(c+f)


class Search:
    def __init__(self, K, trace=False):
        self.K = K
        self.signatures = set() if trace else None
        self.results = Counter()
        self.examples = {}

    def run(self):
        self.extend(((0,), (1,)), (), (1,), 2, (((0, 0),), ((0, 1),)))

    def profile(self, limit):
        return {n: sum(self.results[n, c] for c in range(2, limit+1))
                for n in sorted({m for m, k in self.results if k <= limit})}

    def extend(self, marks, rows, heads, cost, trace):
        if not cap(marks, heads):
            return
        n = len(marks)
        key = n, cost
        self.results[key] += 1
        if self.signatures is not None:
            assert (cost, trace) not in self.signatures
            self.signatures.add((cost, trace))
        if key not in self.examples or self.signatures is not None:
            values = witness(marks, rows)
            actual = direct(values)
            assert actual and actual[0] == cost
            if self.signatures is not None:
                assert actual[1] == trace
            if key not in self.examples or values[-1] < self.examples[key][-1]:
                self.examples[key] = values
        self.visit(marks, rows, heads, marks[-1], cost, trace)

    def visit(self, marks, rows, heads, cursor, cost, trace):
        events = frontier(marks, heads)
        n = len(marks)
        tracking = self.signatures is not None
        if cost < self.K:
            # Open interval after the cursor and before all unprocessed sums.
            extended = tuple(r+(0,) for r in marks)+((0,)*len(cursor)+(1,),)
            inequalities = [r+(0,) for r in rows]
            inequalities.append(tuple(-x for x in cursor)+(1,))
            inequalities.extend(r+(-1,) for r in events)
            cone = constraints(inequalities)
            assert cone is not None
            label = trace + (((0, n),),) if tracking else None
            self.extend(extended, cone, heads+(n,), cost+1, label)
        for current, cone, cells in choices(marks, rows, events):
            consumed = list(heads)
            for i, j in cells:
                consumed[i-1] = j+1
            nxt = tuple(consumed)
            i, j = cells[0]
            value = add(current[i], current[j])
            if len(cells) == 1:
                label = trace + (((0, n), cells[0]),) if tracking else None
                self.extend(current+(value,), cone, nxt+(n,), cost, label)
                if cost == self.K:
                    continue
            elif not cap(current, nxt):
                continue
            label = trace + (tuple(cells),) if tracking else None
            self.visit(current, cone, nxt, value, cost+(len(cells) == 1), label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("K", nargs="?", type=int, default=5)
    args = parser.parse_args()
    if args.K < 2:
        parser.error("The normalization 0,1 requires K at least 2.")
    tests()
    result = Search(args.K, trace=args.K <= 5)
    result.run()
    if result.signatures is not None:
        print(f"Checked all {len(result.signatures)} signatures using exact witnesses.")
        test_subsets(result, 16)
    for k in range(2, args.K+1):
        profile = result.profile(k)
        max_n = max(profile)
        example = min((x[-1], x) for (n, c), x in result.examples.items()
                      if n == max_n and c <= k)[1]
        print(f"K={k}, max n={max_n}, counts for n=2..{max_n} are {list(profile.values())}")
        print(f"Example {example} / {example[1]}")


if __name__ == "__main__":
    main()
