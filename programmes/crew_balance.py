"""Compare makespan and squared-load optima for exactly six jobs on three crews.

Usage: python3 crew_balance.py [--max-duration 12]
An empty crew is allowed. Each set partition of the indexed jobs into at most
three blocks represents all assignments obtained by relabelling the crews.
"""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def crew_partitions(n):
    """Create each set partition once, in order of first use of each crew."""
    partitions = [(0, 0, 0)]
    for job in range(n):
        extended = []
        for blocks in partitions:
            for crew, mask in enumerate(blocks):
                updated = list(blocks)
                updated[crew] |= 1 << job
                extended.append(tuple(updated))
                if mask == 0:
                    break
        partitions = extended
    return partitions


def score(durations, partitions):
    subset_load = [0]
    for duration in durations:
        subset_load += [load + duration for load in subset_load]
    best_max = sum(durations)
    best_squares = best_max ** 2
    worst_tie = best_max
    for first, second, third in partitions:
        a, b, c = subset_load[first], subset_load[second], subset_load[third]
        makespan = max(a, b, c)
        squares = a*a + b*b + c*c
        best_max = min(best_max, makespan)
        if squares < best_squares:
            best_squares = squares
            worst_tie = makespan
        elif squares == best_squares:
            worst_tie = max(worst_tie, makespan)
    return best_max, best_squares, worst_tie


def check_labelled(durations, partitions):
    """Independent witness audit over all labelled assignments, including empties."""
    vectors = set()
    for assignment in product(range(3), repeat=len(durations)):
        loads = [0, 0, 0]
        for duration, crew in zip(durations, assignment):
            loads[crew] += duration
        vectors.add(tuple(sorted(loads)))
    optimum = min(loads[-1] for loads in vectors)
    min_energy = min(sum(x*x for x in loads) for loads in vectors)
    minimizers = sorted(loads for loads in vectors if sum(x*x for x in loads) == min_energy)
    assert (optimum, min_energy, max(loads[-1] for loads in minimizers)) == score(durations, partitions)
    return optimum, min_energy, minimizers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-duration", type=int, default=12)
    args = parser.parse_args()
    if args.max_duration < 1:
        parser.error("max-duration must be positive")
    n = 6
    partitions = crew_partitions(n)
    assert len(partitions) == len(set(partitions)) == 122
    maximum = Fraction(0)
    count = gaps = 0
    witnesses = []
    for durations in combinations_with_replacement(range(1, args.max_duration + 1), n):
        best, _, worst = score(durations, partitions)
        ratio = Fraction(worst, best)
        count += 1
        gaps += worst > best
        if ratio > maximum:
            maximum = ratio
            witnesses = []
        if ratio == maximum:
            witnesses.append(durations)
    assert count == comb(args.max_duration + n - 1, n)
    print(f"Six jobs, three crews, integer durations 1..{args.max_duration}")
    print(f"{count} multisets, {len(partitions)} partitions each, {count * len(partitions)} evaluations")
    print(f"{gaps} multisets with a worst-tie gap, maximum {maximum}, {len(witnesses)} maximizers")
    # The question's example and the k=2 case of Mamageishvili and Penna,
    # arXiv:1512.03484, Theorem 3.1. Check both even outside the requested box.
    prior_examples = [(6, 6, 6, 9, 9, 13), (4, 4, 4, 6, 6, 9)]
    for jobs in sorted(set(witnesses + prior_examples)):
        best, energy, loads = check_labelled(jobs, partitions)
        ratio = Fraction(max(v[-1] for v in loads), best)
        print(f"{jobs}: makespan optimum {best}, energy {energy}, minimizing loads {loads}, ratio {ratio}")


if __name__ == "__main__":
    main()
