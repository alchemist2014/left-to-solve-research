"""Integer and rational checks of the endpoint sum and regulator identities."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import isqrt, lcm
import json


def differences(a):
    return Counter(y-x for x,y in combinations(sorted(a),2))


def finite_checks():
    cases = widths = exact = 0
    for d in range(2,14):
        for mask in range(1,1 << (d-1)):
            a = [0] + [i for i in range(1,d) if mask>>(i-1)&1] + [d]
            r = differences(a)
            left = [x for x in a if 2*x<d]
            right = [d-y for y in a if 2*y>d]
            within = differences(left) + differences(right)
            n = len(a)
            s = sum(m-1 for m in r.values())
            assert s == n*(n-1)//2-len(r)
            gaps = sorted(d-v for v in r)
            gap = max(v-u for u,v in zip(gaps,gaps[1:]))
            assert gaps[0] == 0 and 2*gaps[-1]>=d
            near = [v for v in gaps if 2*v<d]
            pair_sums=sorted({x+y for x,y in combinations_with_replacement(a,2)})
            sum_gap=max(y-x for x,y in zip(pair_sums,pair_sums[1:]))
            sums_near=[v for v in pair_sums if 2*v<d]+[2*d-v for v in pair_sums if 2*(2*d-v)<d]
            tails = Counter(x+y for x in left for y in right)
            assert all(tails[v] == r[d-v] for v in near)
            cases += 1
            exact += s == 0
            for h in range(1,d+1):
                # Smooth norms by directly summing all overlaps of endpoint intervals.
                norm = sum(max(0,h-abs(x-y)) for marks in (left,right)
                           for x in marks for y in marks)
                surplus = sum((h-v)*(m-1) for v,m in r.items() if v<h)
                assert norm == h*(len(left)+len(right))+2*sum(max(0,h-v)*m for v,m in within.items())
                assert norm <= h*(n+h-1)+2*surplus
                den = lcm(*(v+h for v in near))
                harmonic = sum(den//(v+h) for v in near)
                # Strong rational lower approximation to pi, 333/106 < pi.
                # Checking the stronger inequality certifies this bounded test.
                assert 212 * harmonic*h*h <= 333*den*norm
                # Integral lower bound from the left rectangles. Approximate
                # log(1+d/(4h)) from above via rational half-step rectangles.
                end = d
                weights = [2*h+i for i in range(end)]
                # No floating point or quadrature for the actual analytic result.
                den2 = lcm(den,*weights)
                upper_riemann = sum(den2//w for w in weights)
                assert upper_riemann <= gap*harmonic*(den2//den)
                ds=lcm(den2,*(v+h for v in sums_near),*(2*v+h for v in left+right))
                sum_weights=sum(ds//(v+h) for v in sums_near)
                diag=sum(ds//(2*v+h) for v in left+right)
                assert (2*sum_weights-diag)*106*h*h<=333*ds*norm
                assert 2*upper_riemann*(ds//den2)<=sum_gap*sum_weights
                widths += 1
    return dict(sets=cases,sidon_sets=exact,window_tests=widths,max_diameter=13)


def regulator_checks():
    # These cores are Mian-Chowla prefixes. Size bounds in the theorem
    # use dense Bose-Chowla or Singer cores instead.
    core = [0]
    for i in range(1,12):
        v=core[-1]+1
        while max(differences(core+[v]).values())>1:
            v+=1
        core.append(v)
    tests=0
    for m in range(3,len(core)+1):
        for g in range(1,24):
            k=1
            while g*k*k<core[m-1]:
                k+=1
            d=g*k*k
            ruler={g*i for i in range(k)} | {g*k*j for j in range(1,k+1)}
            a=set(core[:m]) | ruler | {d-x for x in ruler}
            diff=differences(a)
            sums={x+y for x,y in combinations_with_replacement(a,2)}
            assert set(range(g,d+1,g))<=set(diff)
            assert set(range(0,2*d+1,g))<=sums
            for values in (diff,sums):
                ordered=sorted(values)
                assert max(y-x for x,y in zip(ordered,ordered[1:]))<=g
            n=len(a)
            assert len(diff)>=m*(m-1)//2 and len(sums)>=m*(m+1)//2
            assert n-m<=4*k
            tests+=1
    return dict(cases=tests,core_sizes=[3,12],steps=[1,23])


def prescribed_cardinality():
    checks = 0
    bounds = []
    for n in (29, 37, 52, 75, 103, 139):
        p=next(j for j in range(n,2*n) if all(j%i for i in range(2,isqrt(j)+1)))
        for f in (77, 135, 210, 729, n*n, n**3):
            g=min(f,n*n)
            k=isqrt((4*n*n-1)//g)+1
            d=g*k*k
            m=n-4*k
            if m<3:
                continue
            core={2*p*i+i*i%p for i in range(m)}
            assert max(differences(core).values())==1 and max(core)<=4*n*n
            ruler={g*i for i in range(k)} | {g*k*j for j in range(1,k+1)}
            marks=core|ruler|{d-r for r in ruler}
            for x in range(d+1):
                if len(marks)==n:
                    break
                marks.add(x)
            assert len(marks)==n and min(marks)==0 and max(marks)==d and 4*n*n<=d<=9*n*n
            diff=sorted(differences(marks))
            sums=sorted({x+y for x,y in combinations_with_replacement(marks,2)})
            assert max(b-a for a,b in zip(diff,diff[1:]))<=g
            assert max(b-a for a,b in zip(sums,sums[1:]))<=g
            assert len(diff)>=m*(m-1)//2 and len(sums)>=m*(m+1)//2
            checks+=1
            bounds.append(n)
    return dict(instances=checks,minimum_size=min(bounds),maximum_size=max(bounds))


def even_order_checks():
    count = 0
    multiset_pairs = 0
    for k in (1,2,3):
        for ambient in range(2,9):
            for m in range(2,min(5,ambient+1)):
                for marks in combinations(range(ambient),m):
                    if marks[0] or marks[-1]!=ambient-1:
                        continue
                    top=list(combinations_with_replacement(marks,2*k))
                    if len({sum(t) for t in top})!=len(top):
                        continue
                    words=list(combinations_with_replacement(marks,k))
                    r=differences(sum(t) for t in words)
                    surplus=sum(x-1 for x in r.values())
                    overlap=0
                    for x,y in combinations(words,2):
                        if set(x).isdisjoint(y):
                            assert r[abs(sum(x)-sum(y))]==1
                        else:
                            overlap+=1
                        multiset_pairs+=1
                    assert surplus<=overlap
                    count+=1
    return dict(sets_and_orders=count,multiset_pairs=multiset_pairs,orders=[2,4,6])


if __name__=='__main__':
    print(json.dumps(dict(energies=finite_checks(),regulators=regulator_checks(),prescribed_sizes=prescribed_cardinality(),even_orders=even_order_checks()),indent=2))
