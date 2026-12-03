"""Exhaust short overlaps h=2M-p in a zero-or-two unordered sum lift."""
import argparse
import json
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def insert(marks, counts, x):
    targets = [x + a for a in marks] + [2 * x]
    if any(counts[y] == 2 for y in targets):
        return False
    for y in targets:
        counts[y] += 1
    marks.append(x)
    return True


def drop(marks, counts):
    x = marks.pop()
    for y in [x + a for a in marks] + [2 * x]:
        counts[y] -= 1


def reconstruct(single, limit):
    marks = [0]
    counts = [0] * (2 * limit + 1)
    counts[0] = 1
    for x in range(1, limit + 1):
        if x > 2 * marks[-1] and x > max(single):
            return marks, x
        r = counts[x]
        if x in single and r == 2:
            return marks, x
        needed = (x in single and r == 0) or (x not in single and r == 1)
        if needed and not insert(marks, counts, x):
            return marks, x
    return marks, limit + 1


def run(h, limit):
    marks = [0]
    counts = [0] * (2 * h + 1)
    counts[0] = 1
    info = dict(left_prefixes=0, mirrored_prefixes=0, both_survive_limit=0,
                max_possible_M=0, modular_tests=0, solutions=[])

    def test():
        if counts[h] != 1:
            return
        info['left_prefixes'] += 1
        single = {s for s in range(h + 1) if counts[s] == 1}
        if gcd(*single) != 1:
            return
        reflected = {h - s for s in single}
        right, stop = reconstruct(reflected, h)
        if stop <= h:
            return
        info['mirrored_prefixes'] += 1
        left, stop_l = reconstruct(single, limit)
        right, stop_r = reconstruct(reflected, limit)
        stop = min(stop_l, stop_r)
        if stop > limit:
            info['both_survive_limit'] += 1
        for M in left:
            if not h < M < stop or M not in right:
                continue
            info['max_possible_M'] = max(info['max_possible_M'], M)
            p = 2 * M - h
            A = [x for x in left if x <= M]
            if not prime(p) or [M - x for x in reversed(A)] != [x for x in right if x <= M]:
                continue
            info['modular_tests'] += 1
            mod = [0] * p
            for i, a in enumerate(A):
                for b in A[i:]:
                    mod[(a + b) % p] += 1
            if all(r in (0, 2) for r in mod):
                info['solutions'].append(dict(p=p, marks=A))

    def visit(x):
        if x > h:
            test()
            return
        visit(x + 1)
        if insert(marks, counts, x):
            visit(x + 1)
            drop(marks, counts)

    visit(1)
    return info


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('max_h', type=int)
    parser.add_argument('limit', type=int)
    args = parser.parse_args()
    print(json.dumps({h: run(h, args.limit) for h in range(1, args.max_h + 1, 2)}, indent=2))
