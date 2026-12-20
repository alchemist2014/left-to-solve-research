"""Two-closure chain construction. Integer checks and rational logarithm bounds.

Python 3.11 or higher, with assertions enabled. Uses the physical solver in
verify_two.py for an independent check at every small partition listed.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import lcm
import json

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')
if __package__:
    from .verify_two import physical
else:
    from verify_two import physical


def lower_bound(x):
    n = (x * 10**12) // 1
    return f'{n // 10**12}.{n % 10**12:012d}'


def upper_bound(x):
    n = -((-x * 10**12) // 1)
    return f'{n // 10**12}.{n % 10**12:012d}'


def chain(prices, k, h, r):
    """Build a physical graph, a prior and the claimed exact formulas."""
    n = len(prices) - 1
    assert prices[0] == 1 < r < prices[k] < h < prices[n]
    assert all(isinstance(x, F) for x in prices)
    assert all(x < y for x, y in zip(prices, prices[1:]))
    c = [0] + [(y - x) / (1 + y) for x, y in zip(prices, prices[1:])]
    A = sum(c[:k+1]) / (1 - sum(c[k+1:]))
    a = c[:k+1] + [A * v for v in c[k+1:]]
    b = [r * v / d if d > h else F(0) for v, d in zip(a, prices)]
    B = sum(b)
    assert sum(a) == A and 0 <= B <= A < F(1, 2)
    nu = (1 - A - B) / (2 * r + 1)
    mu = r * nu
    arms = {f'v{j}': v for j, v in enumerate(prices)}
    arms.update(d=r, e=r)
    tree = {f'f{i}': (f'v{i-1}', f'v{i}') for i in range(1, n+1)}
    tree.update(X=(f'v{n}', 't'), D=('d', 'y'), E=('e', 'y'), Y=('y', 't'))
    worlds = {('X', 'D'): mu, ('X', 'E'): mu, ('D', 'E'): nu}
    for i in range(1, n + 1):
        worlds[f'f{i}', 'Y'] = a[i]
        if b[i]:
            worlds[f'f{i}', 'X'] = b[i]
    assert sum(worlds.values()) == 1 and min(worlds.values()) > 0
    p, q = prices[k], prices[-1]
    S = p - 1 + A * (q - p)
    T = sum((1 + d) * v for d, v in zip(prices, b))
    I = S - A + r * B + (1 - A - B) * (2*r*r + 1) / (2*r + 1)
    L = 1 + 2*r + S - 2*r*A + 2*T - (1+r)*B
    R = 1 + 2*r + A*(q-1) - (1+r)*B
    predicted = {'v0': L, 'd': R, 'e': R}
    for j in range(1, n+1):
        change = prices[j] - prices[j-1] - (1 + prices[j]) * (a[j] + b[j])
        assert change >= 0 and (change == 0) == (j <= k)
        predicted[f'v{j}'] = predicted[f'v{j-1}'] + change
    return arms, tree, worlds, I, predicted


def components(arms, tree, worlds):
    """Free inspection oracle built directly from the remaining undirected roads.

    For every first arm, give the traveller the entire accessible component
    and all incident observations. After a failure, test every possible new
    arm and price its outcomes. Check that a second failure from a new
    component always identifies the world. No chain formulas are used.
    """
    adj = defaultdict(dict)
    for f, (a, b) in tree.items():
        adj[a][f] = b
        adj[b][f] = a
    assert arms.keys() <= adj.keys()
    obs = {}
    prices = {}
    informed = {}
    for w in worlds:
        seen = {}
        for start in sorted(adj):
            if start in seen:
                continue
            stack = [start]
            reached = {start}
            info = set()
            while stack:
                v = stack.pop()
                for f, u in adj[v].items():
                    if f in w:
                        info.add(f)
                    elif u not in reached:
                        reached.add(u)
                        stack.append(u)
            options = frozenset(arms.keys() & reached)
            if 't' in reached:
                signal = None
                informed[w] = min(arms[x] for x in options)
            else:
                signal = (options, frozenset(info))
                assert len(info) in (1, 2)
                prices[signal] = min(arms[x] for x in options)
            for v in reached:
                seen[v] = signal
        obs[w] = seen
    first = {}
    tests = 0
    for a in arms:
        groups = defaultdict(list)
        total = arms[a]
        for w, mass in worlds.items():
            sig = obs[w][a]
            if sig is not None:
                total += mass * prices[sig]
                groups[sig].append(w)
        for sig, subset in groups.items():
            candidates = []
            for b in arms.keys() - sig[0]:
                cost = 0
                tests += 1
                for w in subset:
                    second = obs[w][b]
                    case = arms[b]
                    if second is not None:
                        assert second != sig and sig[1] | second[1] == set(w)
                        case += prices[second] + informed[w]
                    cost += worlds[w] * case
                candidates.append(cost)
            total += min(candidates)
        first[a] = total
    return sum(worlds[w] * x for w, x in informed.items()), first, tests


def check(prices, k, h, r, small=False):
    arms, tree, worlds, I, predicted = chain(prices, k, h, r)
    actual, first, count = components(arms, tree, worlds)
    assert actual == I and first == predicted
    den = lcm(*(v.denominator for v in arms.values()))
    scale = den * 10000
    lower = min(first.values()) / (I + F(len(prices), scale))
    result = dict(n=len(prices)-1, vertices=len(tree)+2, edges=len(tree)+len(arms),
                  worlds=len(worlds), first_choices=len(arms), second_choices=count,
                  scale=scale, informed_upper=upper_bound(I), left_lower=lower_bound(first['v0']),
                  right_lower=lower_bound(first['d']), guaranteed=lower_bound(lower))
    if small:
        wt = lcm(*(v.denominator for v in worlds.values()))
        lengths = {i: int(x * scale) for i, x in arms.items()}
        prior = {w: int(m * wt) for w, m in worlds.items()}
        free = physical(lengths, tree, prior)
        positive = physical(lengths, tree, prior, step=1)
        assert free['online'] == wt * scale * min(first.values())
        assert free['informed'] == wt * scale * I
        assert F(positive['online'], positive['informed']) >= lower
        result['posteriors'] = free['posteriors']
    else:
        assert scale == 37400000 and lower > F('3.00516705')
    return result


def log_bounds(z):
    assert z > 1
    u = (z - 1) / (z + 1)
    low = 2 * sum(u**(2*j+1) / (2*j+1) for j in range(12))
    return low, low + 2 * u**25 / (25 * (1-u*u))


def limits():
    p, q, r, h = F(10, 9), F(73, 40), F(21, 20), F(63703, 50000)
    c0, c1 = log_bounds((1+p)/2)
    q0, q1 = log_bounds((1+q)/(1+p))
    b0, b1 = log_bounds(q*(1+h)/(h*(1+q)))
    t0, _ = log_bounds(q/h)
    assert q1 < 1
    A0, A1 = c0/(1-q0), c1/(1-q1)
    assert 0 < A0 < A1 < F('0.077')
    B0, B1 = A0*r*b0, A1*r*b1
    S0, S1 = p-1+A0*(q-p), p-1+A1*(q-p)
    I1 = S1-A0+r*B1+(1-A0-B0)*(2*r*r+1)/(2*r+1)
    L0 = 1+2*r+S0-2*r*A1+2*A0*r*t0-(1+r)*B1
    R0 = 1+2*r+A0*(q-1)-(1+r)*B1
    assert I1 < F('1.044464597')
    assert L0 > F('3.139550175') and R0 > F('3.139550286')
    assert F('3.139550175') / F('1.044464597') > F('3.00589429')
    return dict(A_upper=upper_bound(A1), B_upper=upper_bound(B1), informed_upper=upper_bound(I1),
                left_lower=lower_bound(L0), right_lower=lower_bound(R0),
                guaranteed_lower='3.00589429')


def main():
    r, h = F(21, 20), F(63703, 50000)
    small = []
    for n in range(3, 9):
        for k in range(1, n-1):
            p, q = F(10, 9), F(73, 40)
            prices = [1 + (p-1)*j/k for j in range(k+1)]
            prices += [p + (q-p)*j/(n-k) for j in range(1, n-k+1)]
            small.append(check(prices, k, h, r, True))
    prices = [1 + F(j, 220) for j in range(23)]
    prices += [F(11, 10) + F(7*j, 340) for j in range(1, 35)]
    report = dict(limits=limits(), finite=check(prices, 22, h, r),
                  small_graphs=len(small), small_posteriors=sum(x['posteriors'] for x in small),
                  small_first_choices=sum(x['first_choices'] for x in small),
                  small_second_choices=sum(x['second_choices'] for x in small))
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

