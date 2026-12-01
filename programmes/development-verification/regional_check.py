"""Exact, independent finite checks for three regional infrastructure research notes."""
from fractions import Fraction
from itertools import combinations, product


def coverage_test():
    placements = 0
    for arms in range(3, 8):
        n = 2*arms+1
        edges = [(0, i) for i in range(1, arms+1)]
        edges.extend((i, arms+i) for i in range(1, arms+1))
        incidence = [sum(1 << j for j, edge in enumerate(edges) if i in edge)
                     for i in range(n)]
        frontier = [0]*(n+1)
        for chosen in range(1 << n):
            covered = 0
            for i, mask in enumerate(incidence):
                if chosen & (1 << i):
                    covered |= mask
            k = chosen.bit_count()
            frontier[k] = max(frontier[k], covered.bit_count())
            placements += 1
        for k, value in enumerate(frontier):
            predicted = 0 if k == 0 else min(2*arms, max(2*min(k, arms), arms+k-1))
            assert value == predicted
            if 1 < k < arms:
                assert value < arms + Fraction(arms*(k-1), arms-1)
            if 1 <= k < arms:
                critical = max(Fraction(v-value, (j-k)**2)
                               for j,v in enumerate(frontier) if j != k)
                assert critical == (2 if k == arms-1 else 1)
    return placements


def reserve_greedy(net, capacity, initial, quantum):
    reserve = [0]*(len(net)+1)
    for t in reversed(range(len(net))):
        reserve[t] = max(0, reserve[t+1]-net[t])
        if reserve[t] > capacity:
            return -1
    if initial < reserve[0]:
        return -1
    count = 0
    storage = initial
    for t, increment in enumerate(net):
        available = storage + increment
        if available >= reserve[t+1]+quantum:
            count += 1
            available -= quantum
        storage = min(capacity, available)
    return count


def varying_targets(net, capacity, initial, targets):
    # Among schedules satisfying exactly j targets, only the fullest tank matters.
    states = {0: initial}
    for increment, target in zip(net, targets):
        following = {}
        for j, storage in states.items():
            for take in (0,1):
                left = storage+increment-take*target
                if left >= 0:
                    index = j+take
                    following[index] = max(following.get(index,-1), min(capacity,left))
        states = following
    return max(states, default=-1)


def release_plans(net, capacity, initial, targets):
    feasible = []
    for decisions in product((0,1), repeat=len(net)):
        level = initial
        for increment, q, take in zip(net, targets, decisions):
            level += increment - take*q
            if level < 0:
                break
            level = min(capacity, level)
        else:
            feasible.append(decisions)
    return feasible


def reservoir_test():
    fixed = varied = 0
    for net in product(range(-2,3), repeat=4):
        for cap in range(4):
            for initial in range(cap+1):
                for q in (1,2):
                    plans = release_plans(net, cap, initial, (q,)*4)
                    assert reserve_greedy(net, cap, initial, q) == max(map(sum, plans), default=-1)
                    fixed += 1
    for net in product(range(-1,2), repeat=4):
        for q in product((1,2), repeat=4):
            for cap in range(4):
                for initial in range(cap+1):
                    plans = release_plans(net, cap, initial, q)
                    assert varying_targets(net,cap,initial,q) == max(map(sum,plans),default=-1)
                    varied += 1
    feasible = release_plans([1]*3,1,1,[2]*3)
    assert (0,1,0) in feasible and (1,0,1) in feasible
    assert (1,1,0) not in feasible and (0,1,1) not in feasible
    return fixed, varied


def robust_cut(windows, needs, capacity, lost):
    for size in range(1,len(needs)+1):
        for group in combinations(range(len(needs)),size):
            uses = [min(c, sum(bool(windows[i] & (1<<t)) for i in group))
                    for t,c in enumerate(capacity)]
            if sum(needs[i] for i in group) > sum(sorted(uses)[:len(uses)-lost]):
                return False
    return True


def feasible_calendars(windows, needs, capacity):
    # Enumerate all schedules with exactly the requested units for each bus.
    horizon = len(capacity)
    choices = [[s for s in range(1 << horizon)
                if s & w == s and s.bit_count() == d] for w,d in zip(windows, needs)]
    occupied = set()
    for assignment in product(*choices):
        if all(sum(bool(s & (1<<t)) for s in assignment) <= c
               for t,c in enumerate(capacity)):
            used = 0
            for s in assignment:
                used |= s
            occupied.add(used)
    return [any(used & closed == 0 for used in occupied) for closed in range(1<<horizon)]


def depot_test():
    cases = 0
    for windows in product(range(8),repeat=3):
        for needs in product((1,2),repeat=3):
            for capacity in [(1,1,1),(1,2,1),(2,2,2)]:
                calendars = feasible_calendars(windows, needs, capacity)
                for lost in range(4):
                    feasible = all(ok for s,ok in enumerate(calendars) if s.bit_count() <= lost)
                    assert robust_cut(windows, needs, capacity, lost) == feasible
                    cases += 1
    assert not robust_cut((3,3,12),(1,1,1),(1,1,1,1),1)
    assert robust_cut((3,3,12),(1,1,1),(1,1,1,1),0)
    for horizon, expected in ((3,False), (4,True)):
        windows = ((1<<horizon)-1,)*5
        needs = (1,)*5
        capacity = (2,)*horizon
        calendars = feasible_calendars(windows,needs,capacity)
        assert all(ok for s,ok in enumerate(calendars) if s.bit_count() <= 1) == expected
        assert robust_cut(windows,needs,capacity,1) == expected
    return cases


if __name__ == '__main__':
    print('sensor placements', coverage_test())
    print('reservoir instances (fixed and varying targets)', reservoir_test())
    print('depot robustness decisions', depot_test())
