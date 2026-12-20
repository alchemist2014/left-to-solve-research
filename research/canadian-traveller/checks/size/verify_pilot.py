"""Local pilot transitions in fortieths of a price unit.

The small squared thresholds are artificial stress values. The published
rule uses 2G/W. Validate the optimized veto on all cached queries here.
"""

import json
from ctp.apex import _Pilot
from ctp.size import mark_credit
from itertools import product, permutations
from functools import lru_cache

# Integer units of 1/40 of a local price. Each history has three prior failures.
mchoices = (40, 46, 57, 70)
prices = (43, 52, 66)
zs = range(40, 101)
wthreshold = (17, 95, 208, 1152, 2**130)


# C means 2G/W in squared integer units. Small values stress both sides of the veto.
@lru_cache(None)
def veto(m, pos, z, C):
    def test(v):
        n = sum(2 * i < pos and val <= z - v for i, val in enumerate(m))
        return n * v * v > C and n > sum(z - v < val <= z for val in m)

    single = any(test(z - val) for val in m if val < z)
    brute = any(test(v) for v in range(1, z - min(m) + 1))
    assert single == brute
    records = [(2 * i, val) for i, val in enumerate(m)]
    assert _Pilot(0, z, C).veto(records, pos) == single
    return single


def threshold(m, z, C):
    # Does [z-1,z] touch a listed threshold? All comparisons stay integral.
    if any(z - 1 <= val <= z for val in m + prices):
        return True
    for val in m + prices:
        if val > z:
            continue
        for n in (1, 2, 3):
            if n * max(z - 1 - val, 0) ** 2 <= C <= n * (z - val) ** 2:
                return True
    return False


def verify():
    veto.cache_clear()
    runs = changes = skips = passT = changedtype = 0
    for m in product(mchoices, repeat=3):
        for C in wthreshold:
            touched = {z for z in zs if threshold(m, z, C)}
            for p in permutations(prices):
                for T in (43, 48, 52, 60, 66, 71):
                    y = next(i for i, val in enumerate(p) if val <= T)
                    for lo in range(y + 1):
                        for hi in range(y, 3):
                            o = min(range(lo, hi + 1), key=lambda i: p[i])
                            u = p[o]
                            previous, lastpilot = None, False
                            for z in zs:
                                runs += 1
                                x = o
                                pilot = False
                                if u < z:
                                    y2 = next(i for i, val in enumerate(p) if val <= z)
                                    if not veto(m, 2 * y2 + 1, z, C):
                                        pilot = True
                                        x = y2
                                    else:
                                        skips += 1
                                credit = p[x] <= T
                                mark = lo if credit else x
                                assert mark_credit(x, lo, p[x], T, True) == (mark, credit)
                                state = (x, credit, mark)
                                assert x <= o and (not credit or lo <= x <= hi)
                                assert all(val > p[x] for val in p[:x])
                                assert all(val > T for val in p[:mark])
                                if previous is not None:
                                    if state != previous:
                                        changes += 1
                                        assert z in touched
                                    if z == T + 1 and pilot and lastpilot and x == previous[0]:
                                        passT += 1
                                        assert state == previous
                                        if mark != x:
                                            changedtype += 1
                                previous = state
                                lastpilot = pilot

    return dict(
        states=runs,
        listed_changes=changes,
        vetoes=skips,
        same_pilot_across_cutoff=passT,
        nontrivial_anchor=changedtype,
        brute_comparisons=veto.cache_info().currsize,
        squared_thresholds=wthreshold,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(verify(), indent=2, sort_keys=True))
