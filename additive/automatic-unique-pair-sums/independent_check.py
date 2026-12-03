"""Signed-two support transfer and two-center hidden-cancellation controls."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, combinations
import json


def run(rank=6):
    B=64
    # P={2,3}. Include 3*64^j as well as 64^j,2*64^j and their negatives.
    # This deliberately creates inequivalent tokenizations of the same mark.
    weights=[B**(i+1) for i in range(rank)]
    atoms=[(j,v) for j in range(rank) for v in (-3,-2,-1,1,2,3)]
    descriptions=[()]+[(a,) for a in atoms]+list(combinations_with_replacement(atoms,2))
    lookup={}
    forms=Counter()
    for r in (-1,0,1):
        for desc in descriptions:
            coeffs=[0]*rank
            for j,v in desc: coeffs[j]+=v
            x=r+sum(a*b for a,b in zip(weights,coeffs))
            if x<0: continue
            entry=(r,tuple(coeffs))
            if x in lookup: assert lookup[x]==entry
            lookup[x]=entry
            forms[x]+=1
    # Count numerical pairs first. An independently accumulated count filters
    # the same mark pairs to those on visible coordinates only.
    full=Counter(a+b for a,b in combinations_with_replacement(lookup,2))
    visible=Counter()
    ranks={}
    n_hidden=Counter()
    for a,b in combinations_with_replacement(lookup,2):
        (ra,ca),(rb,cb)=lookup[a],lookup[b]
        total=tuple(x+y for x,y in zip(ca,cb))
        v=a+b
        assert v==ra+rb+sum(t*w for t,w in zip(total,weights))
        s=sum(c!=0 for c in total)
        if v in ranks: assert ranks[v]==s
        ranks[v]=s
        if any(x and x+y==0 for x,y in zip(ca,cb)):
            n_hidden[s]+=1
        else:
            visible[v]+=1
    summaries={}
    for s in range(5):
        keys=[v for v in full if ranks[v]==s]
        if s>=3: assert all(full[v]==visible[v] for v in keys)
        elif s in (1,2): assert any(full[v]>visible[v] for v in keys)
        summaries[s]={'distinct_targets':len(keys),'physical_pairs':sum(full[v] for v in keys),
                      'hidden_cross_mark_pairs':n_hidden[s],
                      'targets_where_visible_only_undercounts':sum(full[v]!=visible[v] for v in keys)}
    assert sum(n_hidden[s] for s in (0,1,2))>0
    return {'centers':rank,'largest_center':str(weights[-1]),'radix':B,
            'distinct_nonnegative_marks':len(lookup),'nonnegative_descriptions':sum(forms.values()),
            'marks_multiple_descriptions':sum(v>1 for v in forms.values()),'by_visible_centers':summaries}


def controls(n):
    B=8
    # Orientation test (subtractive leading-over-lagging scales).
    oriented={(i,j):B**(2*j+1)-B**(2*i) for i in range(n) for j in range(i+1,n)}
    cnt=Counter(a+b for a,b in combinations_with_replacement(oriented.values(),2))
    assert max(cnt.values())==2
    num=0
    for i,j,k,l in combinations(range(n),4):
        assert cnt[oriented[i,j]+oriented[k,l]]==1
        assert cnt[oriented[i,k]+oriented[j,l]]==2
        num+=1
    # Extreme separation and one cancelling center per two-center target.
    sidon=[]; targets=[]
    for i in range(2,n+2):
        t=i**3
        g,h,j=(B**t,B**(t+i),B**(t+2*i))
        sidon.extend([h-g,j-h]);targets.append(j-g)
    c=Counter(a+b for a,b in combinations_with_replacement(sidon,2))
    assert all(v==1 for v in c.values())
    assert all(c[t]==1 for t in targets)
    return {'records':n,'oriented_graph_four_slot_placements':num,'oriented_pair_count':sum(cnt.values()),
            'hidden_sidon_pairs':sum(c.values()),'two_visible_center_targets_using_hidden_center':len(targets)}


if __name__=='__main__':
    print(json.dumps({'signed_mixed_prime_full_finite_alphabet':run(),'physical_controls':controls(20)},indent=2))
