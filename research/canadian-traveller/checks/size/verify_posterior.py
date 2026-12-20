"""Finite comparison of hidden addresses under adaptive failure histories.

A trial is counted as paying only for a nonpoor prefix. The uniqueness
test covers all alternatives, including ones skipped by this accounting.
"""

import json
from fractions import Fraction as F
from itertools import product
from collections import defaultdict, Counter


def vectors(N, h):
    for i in range(N):
        for js in product(range(1, h + 1), repeat=N - 1):
            yield js[:i] + (0,) + js[i:]


def exhaustive_states(N, h):
    P = list(vectors(N, h))
    Q = list(product(range(1, h + 1), repeat=N))
    states = pairs = 0
    # A negative entry means a known collapse, other entries give the greatest side seen.
    for state in product(range(-h, h), repeat=N):

        def fits(J):
            return all((j == -r if r < 0 else (j == 0 or j > r)) for j, r in zip(J, state))

        qcount = sum(fits(J) for J in Q)
        matches = [J for J in P if fits(J)]
        lam = [F(h, h - r) if r >= 0 else F(0) for r in state]
        for i in range(N):
            count = sum(J[i] == 0 for J in matches)
            assert F(count, len(P)) == F(qcount, len(Q)) * lam[i] / N
            if not count:
                continue
            for j in range(N):
                if j == i or state[j] < 0:
                    continue
                for t in range(state[i] + 1, h + 1):
                    count2 = sum(J[j] == 0 and J[i] == t for J in matches)
                    assert count2 == count * lam[j] / h
                    pairs += 1
        states += 1
    return states, pairs


def trials(N, h, d, rule):
    assert rule in ("sides", "final", "adaptive")
    addresses = [path for level in range(1, d + 1) for path in product(range(N), repeat=level)]
    # A single terminal leaf per address represents all terminal choices until the first active frontier.
    arms = [(path, r) for path in addresses for r in range(1, h + 1)]
    arms.extend((path, h + 1) for path in addresses if len(path) == d)
    if rule == "final":
        arms.sort(key=lambda a: (a[1] != h + 1, -len(a[0]), a))
    all_draws = list(product(tuple(vectors(N, h)), repeat=d))
    histories = defaultdict(list)
    multijumps = 0
    for draw_id, draw in enumerate(all_draws):
        address = tuple(J.index(0) for J in draw)

        def probe(arm):
            path, r = arm
            for level, i in enumerate(path):
                t = draw[level][i]
                if t and (level + 1 < len(path) or r >= t):
                    return (level, i, -t)
            if r == h + 1:
                return (d, -1, 0)
            return (len(path) - 1, path[-1], r)

        remaining = [(arm, probe(arm)) for arm in arms]
        history = []
        seed = 7
        stopped = [False] * d
        while remaining:
            idx = seed % len(remaining) if rule == "adaptive" else 0
            arm, answer = remaining[idx]
            path, r = arm
            nextlevel, comb, resp = answer
            jumping = 0
            for level in range(d):
                if stopped[level]:
                    continue
                other = draw[:level] + draw[level + 1 :]
                key = (level, other, tuple(history))
                histories[key].append((draw_id, draw[level], arm, answer))
                if (
                    len(path) >= level + 1
                    and path[:level] == address[:level]
                    and path[level] == address[level]
                ):
                    ri = max(
                        [0]
                        + [a for stage, k, a in history if stage == level and k == address[level]]
                    )
                    if (h + 1 if len(path) > level + 1 else r) > ri + 1:
                        jumping += 1
                if nextlevel > level or nextlevel == level and resp == h:
                    stopped[level] = True
            multijumps += jumping > 1
            if nextlevel == d:
                break
            seed = (31 * seed + 17 * nextlevel + 5 * comb + resp) % 100003
            history.append(answer)
            remaining = [pair for pair in remaining if pair[1] != answer]
        assert all(stopped)
    possible = set()
    charged = set()
    smallest = defaultdict(dict)
    first_poor = defaultdict(set)
    for (level, other, H), rows in histories.items():
        address = tuple(J.index(0) for J in other[:level])
        state = [0] * N
        for stage, i, r in H:
            if stage == level and (r < 0 or state[i] >= 0):
                state[i] = r if r < 0 else max(r, state[i])
        lam = [F(h, h - r) if r >= 0 else F(0) for r in state]
        qcount = 1
        for r in state:
            if r >= 0:
                qcount *= h - r
        counts = Counter(row[1].index(0) for row in rows)
        assert all(counts[i] * h == qcount * lam[i] for i in range(N))
        assert len(set(row[2] for row in rows)) == 1
        path, r = rows[0][2]
        likelihood = sum(lam)
        ispoor = 20 * likelihood < 3 * N
        group = smallest[level, other]
        for draw_id, _, _, _ in rows:
            group[draw_id] = min(group.get(draw_id, N), likelihood)
        if ispoor:
            for draw_id, J, arm, answer in rows:
                first_poor[level, other].add(draw_id)
        if len(path) < level + 1 or path[:level] != address:
            continue
        idx = path[level]
        if state[idx] < 0:
            continue
        s = h + 1 if len(path) > level + 1 else r
        for t in range(state[idx] + 1, s):
            for j in range(N):
                if j == idx or state[j] < 0:
                    continue
                pay = [row for row in rows if row[1][j] == 0 and row[1][idx] == t]
                assert len(pay) * h == counts[idx] * lam[j]
                for draw_id, J, arm, answer in pay:
                    assert answer == (level, idx, -t)
                    key = (draw_id, len(H))
                    assert key not in possible
                    possible.add(key)
                    if not ispoor:
                        charged.add(key)
    for ids in first_poor.values():
        assert 20 * len(ids) <= 3 * N * h ** (N - 1)
    per_group = N * h ** (N - 1)
    assert sum(len(a) for a in smallest.values()) == d * len(all_draws)
    for group in smallest.values():
        assert len(group) == per_group
        for rank, x in enumerate(sorted(group.values()), 1):
            assert rank * N <= per_group * x
    return dict(
        N=N,
        h=h,
        d=d,
        rule=rule,
        draws=len(all_draws),
        prefixes=len(histories),
        alternative_trials=len(possible),
        paying=len(charged),
        jumps=multijumps,
        poor=sum(len(ids) for ids in first_poor.values()),
        cdf_groups=len(smallest),
    )


def verify():
    states = []
    for N, h in ((3, 4), (4, 3), (5, 2)):
        n, p = exhaustive_states(N, h)
        states.append(dict(N=N, h=h, states=n, alternative_equalities=p))
    rows = [
        trials(*params, rule)
        for params in ((3, 2, 3), (3, 3, 2), (7, 3, 1), (8, 2, 1))
        for rule in ("sides", "final", "adaptive")
    ]
    totals = {
        k: sum(a[k] for a in rows)
        for k in (
            "draws",
            "prefixes",
            "alternative_trials",
            "paying",
            "jumps",
            "poor",
            "cdf_groups",
        )
    }
    boundary = trials(14, 1, 1, "final")
    assert boundary["paying"] == 90 and boundary["alternative_trials"] == 91
    return dict(states=states, trials=rows, totals=totals, poor_boundary=boundary)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(verify(), indent=2, sort_keys=True))
