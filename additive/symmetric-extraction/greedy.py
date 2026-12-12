"""Test the choice of signs, the one-point extension, and all relevant sum caps."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
import json


def pairs(points):
    supports = defaultdict(list)
    for x, y in combinations_with_replacement(sorted(points), 2):
        supports[x+y].append((x, y))
    return supports


def admissible(points, g):
    return all(len(ps) <= g for ps in pairs(points).values())


def check(F, g, stats):
    # Coordinates are doubled, then centered at zero.
    radii = sorted((x for x in F if x > 0), reverse=True)
    q = len(radii)
    delta = int(0 in F)
    target = min(len(F), q+g)
    forbidden = {}
    for t, ps in pairs(F).items():
        if t > 0 and len(ps) > g:
            assert len(ps) == g+1 and t % 2 == 0 and (t//2, t//2) in ps
            forbidden[t//2] = {u for pair in ps for u in pair}
            assert len(forbidden[t//2]) == 2*g+1
    assert len(forbidden) <= max(0, q-g)
    if target == len(F):
        assert admissible(F, g)
        stats['whole'] += 1
        return
    D = set(radii[:g-1])
    B = set(F) & {0}
    for x in D:
        B.update([x, -x])
    for x in radii[g-1:]:
        if x not in forbidden:
            B.add(x)
            continue
        y = min(t for t in forbidden[x] if t > x and t not in D)
        assert (y in B) != (-y in B)
        B.add(-x if y in B else x)
        stats['oriented_at_overload'] += 1
    assert admissible(B, g)
    if not delta:
        missing = F-B
        assert len(missing) == q-g+1
        blocked = set()
        for S in forbidden.values():
            P, Q = S-B, {-u for u in S}-B
            assert P and Q and len(P)+len(Q) >= 3
            if len(P) == 1:
                blocked.update(P)
            if len(Q) == 1:
                blocked.update(Q)
        assert blocked == {z for z in missing if not admissible(B | {z}, g)}
        assert len(blocked) <= len(forbidden) < len(missing)
        B.add(min(missing-blocked))
        stats['augmented'] += 1
        if blocked:
            stats['augmented_with_obstructions'] += 1
    assert B <= F and len(B) == target and admissible(B, g)
    stats['proper'] += 1


def main():
    stats = Counter()
    by_g = Counter()
    for span in range(25):
        optional = range(1, span//2+1)
        for mask in range(1 << len(optional)):
            F = {span, -span}
            for i in optional:
                if mask & (1 << (i-1)):
                    F.update([span-2*i, 2*i-span])
            assert F == {-x for x in F}
            stats['parents'] += 1
            cap = max((len(F & {x+d for x in F}) for d in range(2, 2*span+1, 2)), default=0)
            for g in range(1, (len(F)+1)//2+1):
                if cap <= 2*g+1:
                    by_g[g] += 1
                    check(F, g, stats)
    print(json.dumps(dict(span_max=24, stats=stats, by_g=by_g), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
