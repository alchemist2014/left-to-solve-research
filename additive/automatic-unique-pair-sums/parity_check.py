"""Compare formal four-slot parity with literal sums; test the three-slot alternative."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

def actual_sums(marks):
    return Counter(a+b for a,b in combinations_with_replacement(sorted(marks),2))

def exhaustive_tables():
    letters=(1,2)
    centers=[16**k for k in (2,4,6,8)]
    thresholds=(-1,0)
    good=odd=three=quartets=0
    distributions=Counter()
    for table in product(range(4),repeat=4):
        edge={t:[r for k,r in enumerate(thresholds) if mask>>k&1]
              for t,mask in zip(product(letters,repeat=2),table)}
        if not any(edge.values()):continue
        physical={r+x*p+y*q for (x,y),offsets in edge.items()
                  for r in offsets for p,q in combinations(centers,2)}
        physical.update(r+x*p for p in centers for x in (1,2,3,4) for r in (-2,0,1))
        counted=actual_sums(physical)
        all_even=True
        for t in product(letters,repeat=4):
            multiplicity=Counter()
            for (i,j),(k,l) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
                for a in edge[t[i],t[j]]:
                    for b in edge[t[k],t[l]]:
                        multiplicity[a+b]+=1
            for s in range(-2,1):
                target=s+sum(x*c for x,c in zip(t,centers))
                assert counted[target]==multiplicity[s]
                all_even &= not (multiplicity[s]%2)
                quartets+=1
        if not all_even:
            odd+=1
            continue
        assert all(not edge[x,x] for x in letters)
        assert all(edge[x,y]==edge[y,x] for x,y in product(letters,repeat=2))
        good+=1
        for (a,b),offsets in edge.items():
            for r in offsets:
                target=2*r+2*a*centers[0]+b*(centers[1]+centers[2])
                assert counted[target]%2==1
                distributions[counted[target]]+=1;three+=1
    return dict(nonempty_tables=255,quartic_tables=odd,alternating_tables=good,
                four_slot_counts=quartets,three_slot_counts=three,
                odd_multiplicities=dict(distributions))

def no_cap_example():
    output=[]
    for n in range(4,14):
        p=[16**j for j in range(n)]
        a={p[j]-p[i] for i,j in combinations(range(n),2)}
        r=actual_sums(a)
        assert r[p[-1]-p[0]]==n-2
        num=0
        for i,j,k,l in combinations(range(n),4):
            assert r[p[j]-p[i]+p[l]-p[k]]==1
            num+=1
        output.append(dict(indices=n,large_target_count=n-2,four_center_singletons=num))
    return output

if __name__=='__main__':
    print(json.dumps(dict(tables=exhaustive_tables(),unbounded_multiplicity=no_cap_example()),indent=2))
