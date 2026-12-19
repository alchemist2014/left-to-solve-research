"""Cap three with fixed singleton sums 0, 2, 5. Python 3.10+.

Tests the initial bit recurrence, all needed discrepancy windows and the
finite scales for the sharp family. No external packages or symbolic solver.
"""
from collections import Counter
from itertools import combinations_with_replacement as pairs

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

J = (0, 2, 5, 6, 12, 20, 22, 33, 36, 48, 51)


def model(limit):
    values = [1, 3]
    u = 4
    while u <= limit:
        values.append(u)
        u *= 3
    return {0} | {x + y for x, y in pairs(values, 2) if x + y <= limit}


def counts(a):
    return Counter(x + y for x, y in pairs(a, 2))


def beginning():
    """Check only the cap at targets above 648."""
    n = 648
    marks = [0, 2, 4, 5]
    tally = counts(marks)
    visits = 0
    answers = []

    def walk(start):
        nonlocal visits
        visits += 1
        for t in range(start, n + 1):
            if tally[t] in (0, 3):
                continue
            if all(tally[t + x] < 3 for x in marks):
                for x in marks:
                    tally[t + x] += 1
                tally[2 * t] += 1
                marks.append(t)
                walk(t + 1)
                marks.pop()
                tally[2 * t] -= 1
                for x in marks:
                    tally[t + x] -= 1
            if tally[t] == 1:
                return
        answers.append(tuple(marks))

    walk(6)
    assert answers == [tuple(sorted(model(n)))]
    print(f"Initial test through {n}. {visits:,} visits, one list of size {len(answers[0])}.")


def window(old, insert):
    """Check old and mixed pairs only, testing the cap through offset 60.

    At each processed offset keep all histories satisfying the rule so far.
    Enforcing the cap at later offsets uses only already selected marks.
    The two-new-mark sums are outside this window.
    """
    assert old[0] == 2 and max(old) <= 3
    offsets = model(60)
    states = [((), old)]
    last = -1
    endpoints = set()
    for z in range(59):
        after = []
        for history, tally in states:
            c = tally[z]
            if (z or not insert) and c in (0, 2, 3):
                after.append((history, tally))
            if (z or insert) and c in (1, 2):
                new = list(tally)
                for x in offsets:
                    if z + x <= 60:
                        new[z + x] += 1
                if max(new) <= 3:
                    trace = history + (z,)
                    after.append((trace, new))
                    last = z
                    if z == 51:
                        endpoints.add(trace)
        states = after
        if not states:
            return z, last, endpoints
    raise AssertionError("Viable discrepancy through offset 58")


def all_windows():
    bound = 108 * 3**7 - 1
    t = model(bound + 60)
    tally = counts(t)
    assert max(tally.values()) == 3
    cases = Counter()
    seen = {}
    latest = last_mark = -1
    traces = set()
    for v, c in tally.items():
        if not 648 < v <= bound or c - int(v in t) != 2:
            continue
        before = counts(x for x in t if x < v)
        old = tuple(before[v + i] for i in range(61))
        key = old, v not in t
        cases["insertion" if v not in t else "omission"] += 1
        if key not in seen:
            seen[key] = window(*key)
        z, mark, endpoints = seen[key]
        latest = max(latest, z)
        last_mark = max(last_mark, mark)
        traces.update(endpoints)
    assert (latest, last_mark) == (58, 51)
    assert traces == {J}
    print(f"Discrepancies 649 to {bound:,}. {cases['insertion']} insertions, "
          f"{cases['omission']} omissions, {len(seen)} distinct tests.")
    print(f"Latest failure at {latest}, last insertion at {last_mark}, unique endpoint list.")


def extremizers():
    total = 0
    for k in range(3, 20):
        v = 32 * 3**k
        b = model(v - 1)
        a = b | {v + j for j in J}
        r = counts(a)
        assert max(r.values()) <= 3 and v not in model(v)
        assert sorted(n for n in r if r[n] == 1)[:4] == [0, 2, 5, v + 58]
        assert max(a) == v + 51
        total += sum(r.values())
    print(f"Sharp examples, exponents 3 to 19. {total:,} unordered pairs.")


if __name__ == "__main__":
    beginning()
    all_windows()
    extremizers()
