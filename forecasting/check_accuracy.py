"""Exact finite verification of the three accuracy regimes for five reports."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


LABELS = range(3)
START, FIRST, SECOND = Q(1, 3), Q(5, 12), Q(17, 20)


def counts(sequence):
    return tuple(sequence.count(i) for i in LABELS)


def value(q):
    if q <= FIRST:
        return Q(2, 3)
    if q <= SECOND:
        return Q(2, 3) - (12 * q - 5) ** 2 / 78
    return Q(8, 9) * (4 * q - 1) * (1 - q)


def forecast(observed, q):
    if q <= FIRST:
        return (Q(1, 3),) * 3
    u = observed
    if 5 in observed:
        u = tuple(4 if n == 5 else Q(1, 2) for n in observed)
    if q <= SECOND:
        t = (12 * q - 5) / 26
        return tuple((1 - 5 * t) / 3 + t * n for n in u)
    t = (8 * q - 5) / 9
    z = tuple(t * n for n in u)
    decreasing = sorted(z, reverse=True)
    offset = max((sum(decreasing[:k]) - 1) / k for k in (1, 2, 3))
    return tuple(max(Q(0), coordinate - offset) for coordinate in z)


def loss(r, state):
    return sum((x - int(i == state)) ** 2 for i, x in enumerate(r))


def check_upper(q):
    # The affine majorant interpolates the 4:1 losses at K=1 and K=4.
    split = forecast((4, 1, 0), q)
    at_one = loss(split, 1)
    slope = (loss(split, 0) - at_one) / 3
    assert at_one + slope * (4 * q - 1) == value(q)
    losses = {}
    for honest in product(LABELS, repeat=4):
        for extra in LABELS:
            observed = counts(honest + (extra,))
            if observed not in losses:
                r = forecast(observed, q)
                assert sum(r) == 1 and min(r) >= 0
                losses[observed] = tuple(loss(r, state) for state in LABELS)
            for state in LABELS:
                bound = at_one + slope * (honest.count(state) - 1)
                assert losses[observed][state] <= bound, (q, honest, extra, state)


def add_branch(law, mass, state, pattern, extra):
    if mass:
        orders = set(permutations(pattern))
        for honest in orders:
            law[state, honest, extra] += mass / len(orders)


def make_world(q, minority_true):
    law = defaultdict(Q)
    # Mixed branches live within one world; the honest histogram identifies each.
    anchor = max(q, FIRST)
    fraction_anchor = min(Q(1), (q - START) / (FIRST - START))
    consensus = (4 * anchor - 1) / 3 if minority_true else anchor
    for a, b, c in permutations(LABELS):
        base = (1 - fraction_anchor) / 6
        add_branch(law, base * Q(2, 3), a, (a, a, b, c), b)
        add_branch(law, base / 3, c, (a, a, b, b), c)
        high = fraction_anchor / 6
        add_branch(law, high * consensus, a, (a,) * 4, b)
        split_state = b if minority_true else c
        add_branch(law, high * (1 - consensus), split_state, (a, a, a, b), a)
    return law


def check_world(law, q):
    assert sum(law.values()) == 1 and min(law.values()) > 0
    prior = defaultdict(Q)
    marginal = defaultdict(Q)
    oracle_states = defaultdict(set)
    for (state, honest, _), mass in law.items():
        prior[state] += mass
        oracle_states[counts(honest)].add(state)
        for slot, report in enumerate(honest):
            marginal[slot, state, report] += mass
    assert all(len(states) == 1 for states in oracle_states.values())
    for state in LABELS:
        assert prior[state] == Q(1, 3)
        for slot, report in product(range(4), LABELS):
            target = q if report == state else (1 - q) / 2
            assert marginal[slot, state, report] == target * prior[state]


def check_lower(q):
    anchor = max(q, FIRST)
    if q >= SECOND:
        weight = Q(1)
    else:
        weight = (9 - 6 * anchor) / (26 * (1 - anchor))
    assert 0 <= weight <= 1
    joint = defaultdict(lambda: [Q(0) for _ in LABELS])
    for minority_true, coefficient in ((True, weight), (False, 1 - weight)):
        if coefficient == 0:
            continue
        law = make_world(q, minority_true)
        check_world(law, q)
        for (state, honest, extra), mass in law.items():
            observed = counts(honest + (extra,))
            joint[observed][state] += coefficient * mass
    expected_support = set()
    if q < FIRST:
        expected_support.update(permutations((2, 2, 1)))
    if q > START:
        expected_support.update(permutations((4, 1, 0)))
    assert set(joint) == expected_support
    bayes_risk = 0
    for observed, masses in joint.items():
        mass = sum(masses)
        posterior = tuple(m / mass for m in masses)
        assert posterior == forecast(observed, q), (q, observed, posterior)
        bayes_risk += mass * (1 - sum(p * p for p in posterior))
    assert bayes_risk == value(q)


if __name__ == "__main__":
    for k in range(20, 61):
        accuracy = Q(k, 60)
        check_upper(accuracy)
        check_lower(accuracy)
    print("Verified q = k/60 for every k = 20,...,60; 41 exact accuracies.")
    print("Upper bounds verified on 29,889 cases (729 per accuracy).")
    print("All witness marginals, oracle decoders, posteriors and Bayes risks verified.")
    for point in (START, FIRST, Q(2, 3), SECOND, Q(1)):
        print(f"q = {point}, value = {value(point)}")
