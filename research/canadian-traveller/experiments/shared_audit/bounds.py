"""Verify the discrete lower bound without importing the optimizer or its model."""
from collections import defaultdict
from itertools import product

from .reference import require


DEN = 100_000_000


def geometry(cache):
    """Recover segment lengths and the ordered directed arc table from the index."""
    lengths, arcs = [], []
    with cache.open('r', encoding='ascii') as source:
        _, count, sites, _ = map(int, next(source).split())
        for _ in range(sites):
            next(source)
        for e in range(count):
            u, v, size, *positions = map(int, next(source).split())
            require(u < v and len(positions) == 3*size, 'inconsistent index geometry')
            lengths.append(positions[1::3])
            for reverse, bit in enumerate((1, 2)):
                if all(perm & bit for perm in positions[2::3]):
                    arcs.append((e, reverse))
    return lengths, arcs


def cover(lengths, marked, cap):
    """Minimum cover by a prefix DP considering every possible last interval.

    An interval ending at a required position j may start at any i <= j
    in range. It suffices to pay one plus the optimal price through i-1.
    Truncate an overlapping earlier interval without losing any required
    points, so this includes optima that initially had overlapping reports.
    """
    prices = [0]
    for j, cm in enumerate(lengths):
        cheapest = prices[-1]
        if j in marked:
            best = cheapest
            span = cm
            for i in range(j-1, -1, -1):
                span += lengths[i]
                if cap != -1 and span > cap:
                    break
                best = min(best, prices[i])
            cheapest = 1 + best
        prices.append(cheapest)
    return prices[-1]


def _levels(by_size):
    hits = set()
    yield 0, frozenset()
    for amount in sorted(by_size):
        hits.update(by_size[amount])
        yield amount, frozenset(hits)


def build_states(lengths, arcs, rows, cap):
    """Reconstruct every relevant pair of endpoint thresholds and exact price.

    Any physical list determines a greatest satisfied threshold at each end.
    Pricing the two corresponding sets never costs more than this list and
    preserves all its clause hits. Extra positions may also be covered.
    """
    occurrences = {}
    for q, row in enumerate(rows):
        used = set()
        require(row, 'empty clause')
        for a, amount in row:
            require(type(a) is int and 0 <= a < len(arcs) and a not in used, 'bad arc')
            used.add(a)
            e, reverse = arcs[a]
            require(type(amount) is int and 1 <= amount <= len(lengths[e]), 'bad threshold')
            if e not in occurrences:
                occurrences[e] = (defaultdict(set), defaultdict(set))
            occurrences[e][reverse][amount].add(q)
    states = {}
    for e, (finish, start) in occurrences.items():
        options = {}
        n = len(lengths[e])
        for (right, a), (left, b) in product(_levels(finish), _levels(start)):
            hit = tuple(sorted(a | b))
            if hit:
                required = {j for j in range(n) if j < left or j+right >= n}
                cost = cover(lengths[e], required, cap)
                options[hit] = min(options.get(hit, n+1), cost)
        states[e] = sorted(options.items())
    return states


class _Proof:
    def __init__(self, states, n, goal):
        self.states, self.goal = states, goal
        self.n = n
        self.info = dict(lower=goal, denominator=DEN, chains=len(states),
                         states=sum(map(len, states.values())), clauses=n,
                         branches=0, missing=0, packings=0, penalized_chains=0,
                         weights=0, maximum_depth=0)
        self.incidence = [set() for _ in range(n)]
        for e, options in states.items():
            for hits, _ in options:
                for row in hits:
                    self.incidence[row].add(e)

    def _pack(self, entries, covered, fixed, cost):
        require(type(entries) is list, 'invalid weight list')
        weights = [0] * self.n
        for item in entries:
            require(type(item) is list and len(item) == 2, 'invalid weight')
            r, value = item
            require(type(r) is int and 0 <= r < self.n and r not in covered and not weights[r]
                    and type(value) is int and value > 0, 'invalid or duplicate packing row')
            weights[r] = value
        # Any completion chooses at most one state on each remaining chain.
        # The support function for a chain is the largest excess including
        # its zero state. Pay each such excess once in the dual objective.
        objective = DEN*cost + sum(weights)
        for e, options in self.states.items():
            if e in fixed:
                continue
            penalty = 0
            for rows, price in options:
                penalty = max(penalty, sum(weights[r] for r in rows)-DEN*price)
            objective -= penalty
            self.info['penalized_chains'] += int(penalty > 0)
        require(objective > DEN*(self.goal-1), 'insufficient packing bound')
        self.info['packings'] += 1
        self.info['weights'] += len(entries)

    def visit(self, covered, fixed, cost, node):
        require(type(node) is list and node and type(node[0]) is str, 'invalid proof node')
        self.info['maximum_depth'] = max(self.info['maximum_depth'], len(fixed))
        if node[0] == 'pack':
            require(len(node) == 2, 'invalid packing leaf')
            self._pack(node[1], covered, fixed, cost)
        elif node[0] == 'missing':
            require(len(node) == 2, 'invalid missing leaf')
            r = node[1]
            require(type(r) is int and 0 <= r < self.n and r not in covered and
                    self.incidence[r] <= fixed, 'clause is covered or still available')
            self.info['missing'] += 1
        else:
            require(node[0] == 'chain' and len(node) == 3, 'invalid branch')
            e, children = node[1:]
            require(type(e) is int and e in self.states and e not in fixed, 'bad chain branch')
            choices = [((), 0), *self.states[e]]
            require(type(children) is list and len(children) == len(choices), 'missing branch child')
            self.info['branches'] += 1
            for child, (hits, price) in zip(children, choices, strict=True):
                self.visit(covered.union(hits), fixed | {e}, cost+price, child)


def audit(states, n, tree, target):
    """Verify every branch and the exact integer lower bound including sunk costs."""
    require(type(target) is int and target >= 0, 'invalid target')
    proof = _Proof(states, n, target)
    proof.visit(set(), set(), 0, tree)
    return proof.info
