"""Exhaustive finite checks of the uniform hidden-address lower bound.

Uses the full incident-observation solver and an independent dynamic program
on histories of failed slots. All costs, including the positive short lengths,
are scaled to integers. These small trees test the reductions in Section 3.
The asymptotic range is covered separately by rational endpoint bounds.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

if __package__:
    from .verify_physical import solve
else:
    from verify_physical import solve


def parameters():
    # Universally K >= 64000, d <= K^(1/3)/14, n=floor(K/(5d)).
    k0 = 40**3
    kd = 14*40**2
    assert k0 == 64000 and F(40,14) >= 2
    assert kd*(F(1,5)-F(10,51)) >= 1
    assert kd*F(10,51) >= 4300
    spread = F(51,10*14**2*40)
    low = F(4,5)
    high = low+F(2,kd)
    assert spread < F(7,10000) and high < F(8001,10000)
    assert 1-F(1,k0)-2*(1-low)*(1+spread) > F(599,1000)
    assert 2*high*(1+spread) < F(1602,1000)
    assert F(3204,1000*4300)+F(1602,1000)**2/8 < F(322,1000)
    assert F(5,2)*F(51,10)**2/14**3 < F(24,1000)
    excess = F(599-322,2000)-F(24,1000)
    assert excess > F(114,1000)
    # d+1 <= 3d/2 and d+1 <= K. Restore the physical distances.
    net = excess - F(3,2)*(1+spread)/k0
    denominator = (1+spread)*(1+spread+F(1,5*k0))
    assert denominator < F(101,100) and net/denominator >= F(11,100)
    assert F(42,21) == 2 and 42*(F(1,14)-F(1,21)) >= 1
    assert 2*F(51,10) < 21
    factor = F(11,100)*F(99,100)/5/21
    assert factor > F(1,1000)
    return str(factor)


def case(n, d, count, h):
    """n children at each of d splits, count final leaves per address."""
    source, target = (-1,), ()
    K = d*(n-1)+count
    base = 5*n*h*K**2
    step = 5*K**2
    theta = n*K**2
    edge_length = n
    assert F(step,base) == F(1,n*h)
    assert theta == n*step//5 and theta == edge_length*K**2
    addresses = tuple(product(range(n), repeat=d))
    leaves = [a+(j,) for a in addresses for j in range(count)]
    tree = {x[:i] for x in leaves for i in range(1,d+2)}
    price = {a:base+step*sum(int(u>0) for u in a[:d]) for a in tree}
    cover = {x:frozenset(x[:i] for i in range(1,d+2)) for x in leaves}
    for f in tree:
        assert price[f] == min(price[x] for x in leaves if f in cover[x])

    worlds, patterns = {}, {}
    for a in addresses:
        slots = {a[:j]+(i,) for j in range(d) for i in range(n) if a[j]!=i}
        slots.update(a+(i,) for i in range(count))
        assert len(slots)==K and all(len(cover[x]&slots)==1 for x in leaves)
        weights = {f:price[f] - theta*(2<=len(f)<=d and f[-1]==0) for f in slots}
        patterns[a] = weights
        for win,w in weights.items():
            closed = frozenset(slots-{win})
            assert w>0 and closed not in worlds
            worlds[closed] = w

    choices = {}
    @cache
    def test(seen):
        possible = [c for c in worlds if seen<=c]
        assert possible
        total = sum(worlds[c] for c in possible)
        best = None
        for x in leaves:
            if seen&cover[x]:
                continue
            # A test can end immediately on success. Every possible failure
            # has a unique slot and exposes the entire component below it.
            branches = defaultdict(int)
            for c in possible:
                for f in c&cover[x]:
                    branches[f] += worlds[c]
            cost = price[x]*total
            cost += sum(weight*price[f]+test(seen|{f}) for f,weight in branches.items())
            if best is None or cost<best:
                best, choices[seen] = cost, x
        assert best is not None
        return best

    online = test(frozenset())
    edges = {f:(f,f[:-1],0) for f in tree}
    edges.update({(-1,)+x:(source,x,price[x]) for x in leaves})
    direct = sum(price[f]*w for weights in patterns.values() for f,w in weights.items())
    # The unrestricted solver enumerates posteriors even at off-path vertices.
    # Restrict that additional comparison to at most twelve source links.
    states = active = 0
    observed = None
    if len(leaves)<=12:
        cost, optimum, states = solve(source,target,edges,worlds,failures=K-1)
        assert cost==online and optimum==direct
        for f in tree:
            edges[f] = (f,f[:-1],edge_length)
        actual, informed, active = solve(source,target,edges,worlds,failures=K-1)
        assert actual>=online
        assert informed==direct+(d+1)*edge_length*sum(worlds.values())
        observed = str(F(actual,informed))
    # Replay the optimal adaptive choices even in the fictitious last position.
    reprice = 0
    prefix_groups = defaultdict(list)
    for a,weights in patterns.items():
        queries, order, seen = [], [], frozenset()
        for _ in range(K):
            x = choices[seen]
            f, = cover[x].intersection(weights)
            assert f not in seen
            order.append(f)
            queries.append(x)
            seen = seen|{f}
        assert seen == weights.keys()
        D = sum(price[f]*weights[f] for f in order)
        C, loss, credit, excess = D, 0, 0, 0
        for index,f in enumerate(order):
            later = order[index+1:]
            prev = sum(price[g] for g in order[:index])
            C += 2*prev*weights[f]
            loss += sum((price[f]-price[g])**2 for g in later)
            credit += (price[f]-weights[f])*((K-1)*price[f]-2*prev)
            excess += (price[queries[index]]-price[f])*sum(weights[g] for g in order[index:])
        assert C-K*D==credit-loss
        reprice += C+excess
        for level in range(1,d):
            prefix = a[:level-1]
            used = set()
            trial = []
            for i,x in enumerate(queries):
                if x[:level-1]!=prefix or x[level-1] in used:
                    continue
                used.add(x[level-1])
                trial.append((x[level-1], x[level]!=0))
                if x[level-1]==a[level-1]:
                    if x[level]==0 and a[level]!=0:
                        assert order[i] == prefix+(x[level-1],0)
                        assert all(len(f)<=d for f in order[:i])
                    break
                assert order[i]==prefix+(x[level-1],)
                assert price[x]-price[order[i]]>=step*(x[level]!=0)
                assert all(len(f)<=d for f in order[:i+1])
            prefix_groups[prefix].append(trial)
    assert reprice==online
    for trials in prefix_groups.values():
        longest = max(trials,key=len)
        assert len(longest)==n and len({c for c,_ in longest})==n
        assert all(t==longest[:len(t)] for t in trials)
        for j in range(1,n+1):
            assert sum(len(t)==j for t in trials)*n==len(trials)

    # The expression before the final large-K constants also holds on tiny trees.
    A = (K-1)*base-2*(K-count)*(base+step*d)
    B = K*(base+2*step*d)
    b = theta*(A+B)
    average = sum(F(min(0,count*base*step*q-b),n) for q in range(n))
    assert average >= -F(b*b,2*count*base*step*n)-F(b,n)
    bound = (d-1)*(theta*A-F(b,n)+average)-F(K*K*(d*step)**2,2)
    assert online-K*direct>=len(addresses)*bound
    return dict(n=n,d=d,leaves_per_address=count,delta=str(F(step,base)),
                K=K,worlds=len(worlds),groups=len(prefix_groups),
                test_states=len(choices),physical_states_zero=states,
                physical_states_positive=active,test_ratio=str(F(online,direct)),
                physical_ratio=observed)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases = [case(n,d,L,h) for n,d in ((2,2),(2,3),(3,2))
             for L,h in product((1,2,3),(1,10,10**15))]
    report = dict(cases=cases,coefficient=parameters())
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
