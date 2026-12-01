"""Replay the two synthetic models using only the Python standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path


def roles():
    labels='ABCDEFG'
    rows=[[tuple(labels.index(c) for c in pair) for pair in row.split()]
          for row in Path(__file__).with_name('seven-office-rules.txt').read_text().splitlines()
          if not row.startswith('#')]
    assert len(rows)==13 and all(len({x for pair in row for x in pair})==6 for row in rows)
    alone=Counter()
    for assignment in range(128):
        broken=[i for i,row in enumerate(rows) if all(
            ((assignment>>a) & 1)==((assignment>>b) & 1) for a,b in row)]
        assert broken
        if len(broken)==1:
            alone[broken[0]]+=1
    assert len(alone)==13
    triples=list(combinations(range(7),3))
    matchings=0
    for bye in range(7):
        remaining=set(range(7))-{bye}
        for pairs in combinations(combinations(sorted(remaining),2),3):
            if len(set().union(*pairs))!=6:
                continue
            matchings+=1
            bad=[s for s in triples if all((a in s)==(b in s) for a,b in pairs)]
            assert len(bad)==3
            assert [sum(i in s for s in bad) for i in range(7)]==[3 if i==bye else 1 for i in range(7)]
    assert matchings==105
    return dict(assignments=128, each_rule_essential=len(alone), matchings=matchings)


def mask(ids):
    return sum(1<<x for x in ids)


def direct_local(files):
    """Enumerate nonempty file subfamilies and compute their actual union and intersection."""
    states=[(0,-1)]
    for f in files:
        new=[(u|f,i&f) for u,i in states]
        if any(not i and u.bit_count()<=15 for u,i in new):
            return False
        states+=new
    return True


def six_routes():
    core=15
    petals=[mask(range(4+3*i,7+3*i)) for i in range(4)]
    base=[(core^(1<<i))|p for i,p in enumerate(petals)]
    def missing(f):
        return core & ~f
    def type_ok(f):
        omitted=missing(f)
        return not omitted or (omitted.bit_count()==1 and
            all(not (f&p) for i,p in enumerate(petals) if omitted!=1<<i))
    valid=[]
    for xs in combinations(range(18),6):
        f=mask(xs)
        actual=direct_local(base+[f])
        assert actual==type_ok(f)
        if actual:
            valid.append(f)
    rejected=0
    for f,g in combinations(valid,2):
        incompatible=bool(missing(f) and missing(g) and missing(f)!=missing(g) and (f & g & ~core))
        assert direct_local(base+[f,g]) != incompatible
        rejected+=incompatible
    return dict(extension_candidates=comb(18,6), valid=len(valid),
                valid_pairs_tested=comb(len(valid),2), incompatible_pairs=rejected)


def sampling():
    types=[0,1,1,2,2,3,3,3,None,None]
    files=[]
    for j,t in enumerate(types):
        shared=15 if t is None else 15^(1<<t)
        files.append(shared|mask(range(4+3*j,4+3*j+6-shared.bit_count())))
    counts=[]
    for s in range(11):
        count=0
        for indexes in combinations(range(10),s):
            common=-1
            for i in indexes:
                common &= files[i]
            hit=set(types[i] for i in indexes).issuperset(range(4))
            assert (common==0)==hit
            count+=hit
        predicted=0
        for subset in range(16):
            available=sum(t is None or not (subset>>t & 1) for t in types)
            predicted+=(-1)**subset.bit_count() * comb(available,s)
        assert count==predicted
        counts.append(count)
    return dict(subsets=2**10, empty_intersection_by_size=counts)


def general_sampling():
    # File labels may repeat, as in a ledger with many uses of the same routing rule.
    trials = 0
    for r,n in [(1,5),(2,6),(3,6)]:
        values=[x for x in range(1<<(r+1)) if x.bit_count()<=r]
        panels={s:list(combinations(range(n),s)) for s in range(r+1,n+1)}
        for family in combinations_with_replacement(values,n):
            def empty(indexes):
                common=(1<<(r+1))-1
                for i in indexes:
                    common &= family[i]
                return common==0
            if not empty(range(n)):
                continue
            for s,subsets in panels.items():
                count=sum(empty(ix) for ix in subsets)
                assert count*comb(n,r)>=len(subsets)*comb(s,r)
                trials+=1
    return trials


if __name__=='__main__':
    import json
    print(json.dumps(dict(roles=roles(), six_routes=six_routes(), sampling=sampling(), general_sample_bounds=general_sampling()),indent=2))
