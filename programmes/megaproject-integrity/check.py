"""Finite independent checks for the procurement and audit models. Python 3."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def order_checks():
    # Enumerate all orders as ground truth with a mandatory dependency, lot 0 before lot 2.
    n = 3
    assignments = list(permutations(range(n)))
    orders = [p for p in assignments if p.index(0) < p.index(2)]
    cases = 0
    for flat in product(range(3), repeat=n*n):
        price = [flat[i*n:(i+1)*n] for i in range(n)]
        attainable = set()
        for order in orders:
            available = set(range(n))
            result = [None]*n
            for lot in order:
                result[lot] = min(available, key=lambda b: (price[lot][b], b))
                available.remove(result[lot])
            attainable.add(tuple(result))
        for assign in assignments:
            edges = {(0,2)}
            for lot, bidder in enumerate(assign):
                for other in range(n):
                    if (price[lot][other],other) < (price[lot][bidder],bidder):
                        edges.add((assign.index(other),lot))
            remaining = set(range(n))
            while remaining:
                first = [v for v in remaining if all(a not in remaining for a,b in edges if b==v)]
                if not first:
                    break
                remaining.difference_update(first)
            assert (not remaining) == (assign in attainable)
            cases += 1
    return cases


def quantity_checks():
    # Exhaustive feasible quantity vectors vs marginal unit-cost sorting.
    initial = (2,2,2)
    options = [v for v in product(range(5), repeat=3) if sum(v)==6]
    cases = 0
    for delta in product(range(-3,4), repeat=3):
        receiving = sorted(delta*2, reverse=True)
        giving = sorted(delta*2)
        gains = [max(0,a-b) for a,b in zip(receiving,giving)]
        for budget in range(5):
            exact = max(sum((q-2)*d for q,d in zip(v,delta)) for v in options
                        if sum(max(0,q-2) for q in v)<=budget)
            assert exact == sum(gains[:budget])
            cases += 1
    return cases


def ledger_checks():
    cases = 0
    for n in range(2,7):
        for caps in combinations_with_replacement(range(1,4), n):
            # Zero net change, exact package totals. Aggregate achievable amounts by support.
            maxima = {}
            for head in product(*(range(-v,v+1) for v in caps[:-1])):
                tail = -sum(head)
                if abs(tail)>caps[-1]:
                    continue
                delta=head+(tail,)
                support=sum(1<<i for i,v in enumerate(delta) if v)
                amount=sum(max(0,v) for v in delta)
                maxima[support]=max(maxima.get(support,0),amount)
            for audited in range(1<<n):
                left = [c for i,c in enumerate(caps) if not audited>>i&1]
                predicted = max(min(s,sum(left)-s) for k in range(len(left)+1)
                                for group in combinations(left,k) for s in [sum(group)])
                observed = max(v for mask,v in maxima.items() if not mask & audited)
                assert observed==predicted
                cases+=1
    return cases


def spot_checks():
    cases = 0
    for n in range(2,10):
        for h in range(1,n//2+1):
            for k in range(n+1):
                # Enumerate which support and audit panel have empty intersection.
                panels = [sum(1<<i for i in p) for p in combinations(range(n),k)]
                misses = {sum(not (support & panel) for panel in panels)
                          for pos in combinations(range(n),2*h) for support in [sum(1<<i for i in pos)]}
                assert misses=={comb(n-2*h,k)}
                cases+=1
    return cases


def signed_checks():
    cases = 0
    for r,s in product(range(1,5),repeat=2):
        for mask in range(1<<(r+s)):
            mixed = mask ^ (((1<<s)-1)<<r)
            for a,b in product(range(r),range(r,r+s)):
                lc=(mask>>a & 1)-(mask>>b & 1)
                gc=(mixed>>a & 1)+(mixed>>b & 1)
                assert gc == lc+1
                cases+=1
    signatures=[(i,) for i in range(5)]+[(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(1,3)]
    assert max(sum(t in code for code in signatures) for t in range(5))==4
    for pos,neg in permutations(range(12),2):
        assert any((t in signatures[pos])!=(t in signatures[neg]) for t in range(5))
    excluded = {(0,1),(2,3),(4,5)}
    resistant = [edge for edge in combinations(range(6),2) if edge not in excluded]
    assert len(resistant)==12
    assert all(sum(t in code for code in resistant)==4 for t in range(6))
    for pos,neg in permutations(range(12),2):
        for erased in range(6):
            assert any((t in resistant[pos])!=(t in resistant[neg]) for t in range(6) if t!=erased)
    lightest = sorted(m.bit_count() for m in range(16))[:12]
    assert sum(lightest)==19
    return cases


if __name__=='__main__':
    print('candidate award assignments', order_checks())
    print('quantity optimizations', quantity_checks())
    print('audited ledger configurations', ledger_checks())
    print('spot-check support models', spot_checks())
    print('signed/count test identities', signed_checks())
    print('12-package plan verified for all 132 ordered pairs')
    print('six-pool plan verified for all 792 ordered pair/erasure combinations')
    print('three random spot checks at a two-unit threshold:',1-Fraction(comb(8,3),comb(12,3)))
