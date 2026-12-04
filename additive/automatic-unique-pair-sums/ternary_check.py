"""Exact finite checks for two powers in an integer base, using unordered pairs."""

from collections import Counter
from itertools import combinations_with_replacement, combinations
import json


def digit_list(value, base):
    out = []
    while value:
        value, remainder = divmod(value, base)
        out.append(remainder)
    return out


def predicted_full_ternary(digits):
    weight = sum(digits)
    if weight == 2:
        return sum(d > 0 for d in digits[1:])
    if weight == 4:
        return 3 if max(digits) == 1 else 2
    return 0


def full_ternary(length):
    limit = 3**length
    # Obtain marks from all integers using digit sum, not the powers parameterization.
    marks = [m for m in range(limit) if sum(digit_list(m, 3)) == 2]
    reps = Counter(x+y for x, y in combinations_with_replacement(marks, 2) if x+y < limit)
    hist = Counter(reps.values())
    for m in range(limit):
        assert reps[m] == predicted_full_ternary(digit_list(m, 3)), m
    wanted = {2 * 3**m for m in range(1, length)}
    wanted.update(1 + 3**m for m in range(1, length))
    assert {s for s, r in reps.items() if r == 1} == wanted
    loop_values = {2 * 3**i for i in range(length)}
    unique_edges = [(x,y) for x,y in combinations(marks, 2) if x+y < limit and reps[x+y] == 1]
    assert all((x in loop_values) != (y in loop_values) for x,y in unique_edges)
    assert [x+y for x,y in combinations_with_replacement(marks, 2)
            if x == y and x+y < limit and reps[x+y] == 1] == ([4] if length >= 2 else [])
    with_zero = [0] + marks
    augmented = Counter(x+y for x,y in combinations_with_replacement(with_zero, 2) if x+y < limit)
    augmented_hist = Counter(augmented.values())
    for n in range(limit):
        digits = digit_list(n, 3)
        expected = predicted_full_ternary(digits) + int(n == 0 or sum(digits) == 2)
        assert augmented[n] == expected
    assert max(augmented.values()) <= 3
    assert {n for n,r in augmented.items() if r == 1} == {0,2}
    return {"digits":length, "targets_checked":limit, "marks":len(marks),
            "multiplicity_histogram":{"0":limit-len(reps), **dict(sorted(hist.items()))},
            "offdiagonal_singletons":len(unique_edges),
            "augmented_by_zero_histogram":{"0":limit-len(augmented), **dict(sorted(augmented_hist.items()))}}


def arbitrary_graphs(base, vertices):
    slots = list(combinations_with_replacement(range(vertices), 2))
    checks = 0
    for mask in range(1 << len(slots)):
        selected = {edge for i,edge in enumerate(slots) if mask & (1 << i)}
        marks = [base**i + base**j for i,j in selected]
        counts = Counter(x+y for x,y in combinations_with_replacement(marks,2))
        for i,j in combinations(range(vertices), 2):
            want = int((i,j) in selected) + int((i,i) in selected and (j,j) in selected)
            assert counts[2*base**i + 2*base**j] == want
            checks += 1
        for i in range(vertices):
            want = int((i,i) in selected)
            if base == 3:
                want += int((i-1,i-1) in selected and (i-1,i+1) in selected)
                assert counts[2*base**(i+1)] == int((i,i) in selected and (i,i+1) in selected)
                checks += 1
            assert counts[4*base**i] == want
            checks += 1
    return {"base":base,"vertices":vertices,"all_subsets":1 << len(slots),"equalities":checks}


def signed_examples():
    coefficients = [(2,3,1),(2,-3,2),(2,1,3),(3,-1,1),(3,2,3),(4,-3,1),(5,5,2)]
    tests = 0
    candidates = 0
    for base, u, v in coefficients:
        for gap in range(4,16):
            first,second = (u*base**(r*gap)+v*base**((r+1)*gap) for r in (1,3))
            target = first+second
            bound = 4*gap+8
            # For j > bound and i < j, all marks > target, certifying the cutoff.
            assert (v*base+min(0,u))*base**bound > target
            marks = {u*base**i+v*base**j for j in range(1,bound+1) for i in range(j)}
            assert min(marks) > 0
            assert [(x,target-x) for x in marks if x <= target-x and target-x in marks] == [(first,second)]
            tests += 1
            candidates += len(marks)
    return {"coefficient_triples":coefficients,"gaps":[4,15],"certified_target_counts":tests,
            "candidate_first_summands_searched":candidates}


def finite_tail_changes():
    digits = 9
    limit = 3**digits
    powers = [3**i for i in range(digits)]
    tail_intervals = [(3**i, 3**(i+1)) for i in (5,8)]
    low_marks = sorted({a+b for a,b in combinations_with_replacement(powers[:3], 2)} | {0,1,5})
    outcomes = []
    for m in range(4):
        original = {a+b for a,b in combinations_with_replacement(powers[m:], 2)} | {0}
        fixed = original.difference(low_marks)
        exact_sets = 0
        altered_sets = 0
        smallest_count = [limit for _ in tail_intervals]
        for mask in range(1 << len(low_marks)):
            selected = {x for i,x in enumerate(low_marks) if mask & (1 << i)} | fixed
            reps = Counter(x+y for x,y in combinations_with_replacement(selected,2) if x+y < limit)
            singletons = {n for n,r in reps.items() if r == 1}
            if selected == original:
                assert singletons == {0,2*3**m}
                exact_sets += 1
            else:
                observed = [sum(lo <= n < hi for n in singletons) for lo,hi in tail_intervals]
                assert all(r > 0 for r in observed), (m,mask,observed)
                smallest_count = [min(a,b) for a,b in zip(smallest_count,observed)]
                altered_sets += 1
        outcomes.append({"m":m,"unaltered":exact_sets,"altered":altered_sets,
                         "minimum_singletons_per_interval_across_alterations":smallest_count})
    return {"adjustable_marks":low_marks,"independent_singleton_target_intervals":tail_intervals,
            "digits":digits,"results":outcomes}


if __name__ == "__main__":
    print(json.dumps({"full_ternary":[full_ternary(k) for k in range(1,13)],
                      "arbitrary_subgraphs":[arbitrary_graphs(b,4) for b in (3,4,5)],
                      "signed_separated_examples":signed_examples(),
                      "arbitrary_finite_changes_to_exact_tails":finite_tail_changes()}, indent=2))
