"""Exact certificate for five anonymous reports, four honest, three labels."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


LABELS = range(3)
ACCURACY = Q(2, 3)
VALUE = Q(43, 78)


def histogram(reports):
    return tuple(reports.count(i) for i in LABELS)


def forecast(counts):
    if 5 in counts:
        adjusted = tuple(4 if n == 5 else Q(1, 2) for n in counts)
    else:
        adjusted = counts
    return tuple(Q(11 + 9 * n, 78) for n in adjusted)


def brier(prediction, state):
    return sum((p - int(i == state)) ** 2 for i, p in enumerate(prediction))


def check_upper_bound():
    examined = 0
    maxima = [None] * 5
    for honest in product(LABELS, repeat=4):
        for added in LABELS:
            prediction = forecast(histogram(honest + (added,)))
            assert sum(prediction) == 1 and min(prediction) >= 0
            for state in LABELS:
                correct = honest.count(state)
                loss = brier(prediction, state)
                assert loss <= Q(91 - 18 * correct, 78)
                if maxima[correct] is None or loss > maxima[correct]:
                    maxima[correct] = loss
                examined += 1
    assert examined == 3**6
    assert Q(91 - 18 * 4 * ACCURACY, 78) == VALUE
    print(f"Upper certificate checks {examined} ordered cases.")
    print("Maximum loss by honest correct count 0 through 4:", *maxima)


def witness(minority_true):
    # Solve c + (1-c)r = 2/3 for the consensus probability c.
    split_accuracy = Q(1, 4) if minority_true else Q(0)
    consensus = (ACCURACY - split_accuracy) / (1 - split_accuracy)
    law = defaultdict(Q)
    for majority, minority, absent in permutations(LABELS):
        law[(majority, (majority,) * 4, minority)] += consensus / 6
        split_state = minority if minority_true else absent
        for slot in range(4):
            honest = tuple(minority if k == slot else majority for k in range(4))
            law[(split_state, honest, majority)] += (1 - consensus) / 24
    return consensus, law


def check_world(law):
    assert sum(law.values()) == 1
    prior = defaultdict(Q)
    joint = defaultdict(Q)
    oracle = defaultdict(set)
    expected_loss = 0
    for (state, honest, extra), mass in law.items():
        assert mass > 0
        prior[state] += mass
        oracle[histogram(honest)].add(state)
        for slot, label in enumerate(honest):
            joint[(slot, state, label)] += mass
        counts = histogram(honest + (extra,))
        assert sorted(counts) == [0, 1, 4]
        expected_loss += mass * brier(forecast(counts), state)
    assert all(len(states) == 1 for states in oracle.values())
    for state in LABELS:
        assert prior[state] == Q(1, 3)
        for slot in range(4):
            for label in LABELS:
                target = ACCURACY if label == state else Q(1, 6)
                assert joint[(slot, state, label)] / prior[state] == target
    assert expected_loss == VALUE


def check_lower_bound():
    first_consensus, first = witness(minority_true=True)
    second_consensus, second = witness(minority_true=False)
    check_world(first)
    check_world(second)
    # Only the first world's split branch gives the reported minority the truth.
    weight = forecast((4, 1, 0))[1] / (1 - first_consensus)
    assert 0 < weight < 1
    joint = defaultdict(lambda: [Q(0) for _ in LABELS])
    for law, coefficient in ((first, weight), (second, 1 - weight)):
        for (state, honest, extra), mass in law.items():
            counts = histogram(honest + (extra,))
            joint[counts][state] += coefficient * mass
    assert set(joint) == set(permutations((4, 1, 0)))
    bayes_risk = 0
    for counts, state_masses in joint.items():
        mass = sum(state_masses)
        assert mass == Q(1, 6)
        posterior = tuple(m / mass for m in state_masses)
        assert posterior == forecast(counts)
        bayes_risk += mass * (1 - sum(p * p for p in posterior))
    assert bayes_risk == VALUE
    print("Witness consensus probabilities:", first_consensus, second_consensus)
    print("Mixture weights:", weight, 1 - weight)
    print("Posterior on majority, minority, absent:", *forecast((4, 1, 0)))
    print("Bayes risk with zero oracle risk in both worlds:", bayes_risk)


if __name__ == "__main__":
    check_upper_bound()
    check_lower_bound()
