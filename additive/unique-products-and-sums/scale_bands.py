"""Exact integer-prefix consequences of a clean second band, independent of projection."""
from collections import Counter
from itertools import combinations_with_replacement
import json


def obstruction(offsets, cutoff=None):
    pairs = Counter(x + y for x, y in combinations_with_replacement(offsets, 2))
    unique = {z for z, v in pairs.items() if v == 1 and (cutoff is None or z <= cutoff)}
    triples = Counter(x + y for x in offsets for y in unique)
    bad = {s for s, z in pairs.items() if z >= 3}
    bad.update(s for s, z in triples.items() if z >= 3)
    return min(bad, default=None)


def main():
    stack = [(0, 1)]
    records = []
    while stack:
        term = stack.pop()
        bound = 2 * term[-1]
        fail = obstruction(term)
        if fail is not None:
            bound = min(bound, fail)
        records.append(dict(prefix=term, first_unrestricted_obstruction=fail,
                            terminal_cutoff_obstruction=obstruction(term, term[-1] + 1)))
        for nxt in range(term[-1]+1, bound+1):
            proposed = (*term, nxt)
            at = obstruction(proposed)
            if at is None or at > nxt:
                stack.append(proposed)
    records.sort(key=lambda row:row['prefix'])
    return dict(records=records, graded_terminal=[r['prefix'] for r in records
                if r['first_unrestricted_obstruction'] is None],
                truncated_terminal=[r['prefix'] for r in records
                if r['terminal_cutoff_obstruction'] is None])


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
