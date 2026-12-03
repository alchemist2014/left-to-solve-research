"""Bounded independent checks of ordered-template algebra and physical carry lifting."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from random import Random
import json


def polynomial(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def parity_templates(k, offsets):
    passes = 0
    q = list(product(range(k), repeat=4))
    for E in product(range(1<<offsets), repeat=k*k):
        def P(a,b,c,d):
            return polynomial(E[a*k+b],E[c*k+d])
        if any(P(a,b,c,d)^P(a,c,b,d)^P(a,d,b,c) for a,b,c,d in q):
            continue
        passes += 1
        assert all(not E[i*k+i] for i in range(k))
        assert all(E[i*k+j]==E[j*k+i] for i,j in product(range(k),repeat=2))
    return {'letter_types':k,'offsets':offsets,'templates':1<<(offsets*k*k),'passed':passes}


def four_way(arity):
    # Ordered distinct slot indices, including arbitrary nonzero lower offsets.
    choices=list(product((0,1),repeat=arity))
    vectors=[tuple((1+i%3) if (j//2==i and j%2==c[i]) else 0
                   for j in range(2*arity) for i in [j//2]) for c in choices]
    sums=Counter(tuple(x+y for x,y in zip(a,b)) for a,b in combinations(vectors,2))
    assert sums[tuple(1+(j//2)%3 for j in range(2*arity))]==1<<(arity-1)
    return 1<<(arity-1)


def involution_tests():
    # Complete enumeration of arbitrary zero-, one-, and symmetric unequal
    # two-slot coefficient populations on the small scalar alphabet {1,2}.
    # Two low offsets, 0 and 1, may independently occur for each shape.
    trials = reps = unary_controls = 0
    for mask in range(256):
        const, u1, u2, edges = [(mask>>(2*i))&3 for i in range(4)]
        def inside(pos, r):
            vals=tuple(x for x in pos if x)
            if not vals: f=const
            elif len(vals)==1 and vals[0] in (1,2): f=(u1,u2)[vals[0]-1]
            elif len(vals)==2 and sorted(vals)==[1,2]: f=edges
            else: return False
            return 0<=r<2 and bool((f>>r)&1)
        for a,b in ((1,2),(2,1)):
            for offset in range(2):
                if not (edges>>offset)&1: continue
                target=(2*a,b,b)
                pairs=[]
                for x in product(*(range(i+1) for i in target)):
                    y=tuple(i-j for i,j in zip(target,x))
                    for rx in range(2*offset+1):
                        ry=2*offset-rx
                        if not inside(x,rx) or not inside(y,ry): continue
                        if (x,rx)<=(y,ry): pairs.append(((x,rx),(y,ry)))
                def swap(mark):
                    (x,y,z),r=mark
                    return ((x,z,y),r)
                P=set(pairs)
                fixed=[]
                for p in P:
                    image=tuple(sorted(map(swap,p)))
                    assert image in P
                    if image==p: fixed.append(p)
                wanted=tuple(sorted((((a,b,0),offset),((a,0,b),offset))))
                assert fixed==[wanted] and len(P)%2
                trials+=1
                reps+=len(P)
        if not edges:
            for a,f in ((1,u1),(2,u2)):
                for offset in range(2):
                    if not(f>>offset)&1: continue
                    C=sum(inside((a,0),r) and inside((0,a),2*offset-r) for r in range(2*offset+1))
                    assert C%2
                    unary_controls+=1
    return {'all_coefficient_masks':256,'binary_target_tests':trials,
            'unordered_reps':reps,'one_slot_target_tests':unary_controls}


@cache
def splits(target, D):
    # Depth-bounded breadth first search of token-multisets in reverse.
    # An ancestor token can have any exponent down to zero.
    start=tuple(i for i in range(target.bit_length()) if target>>i&1)
    if len(start)>2*D: return {}
    states={start}
    level={start}
    for _ in range(2*D-len(start)):
        new=set()
        for e in level:
            for t in set(e):
                if t==0: continue
                seq=list(e)
                seq.remove(t)
                seq.extend((t-1,t-1))
                new.add(tuple(sorted(seq)))
        states|=new
        level=new
    out=set()
    for tokens in states:
        count=Counter(tokens)
        if any(v>2 for v in count.values()): continue
        both=sum(1<<i for i,v in count.items() if v==2)
        alone=[i for i,v in count.items() if v==1]
        for k in range(len(alone)+1):
            if k+both.bit_count()>D or len(alone)-k+both.bit_count()>D: continue
            for left in combinations(alone,k):
                x=both+sum(1<<i for i in left); y=target-x
                if x<=y: out.add((x,y))
    return out


def physical_checks():
    trials=pairs=0
    checks=Counter()
    # Hand-independent forward integer addition. The small scan tests all sums
    # with up to 12 bits, without assuming inverse carries are correctly localized.
    for D in (1,2,3,4):
        counts=Counter()
        marks=[x for x in range(1<<10) if x.bit_count()<=D]
        for a,b in combinations_with_replacement(marks,2):
            counts[a+b]+=1
        for target in range(1<<10):
            out=splits(target,D)
            assert len(out)==counts[target]
            assert all(a+b==target and a.bit_count()<=D and b.bit_count()<=D for a,b in out)
            bits=[j for j in range(target.bit_length()) if target>>j&1]
            for a,b in out:
                assert all(any(i<=j<=i+2*D-len(bits) for j in bits)
                           for i in range((a|b).bit_length()) if (a|b)>>i&1)
            trials+=1; pairs+=len(out)
        splits.cache_clear()
    # Wide separated copies of vector slots, deliberately crossing successive
    # powers inside a slot and with unequal physical positions in each copy.
    # Bound locations from target bits; project operands back into dyadic
    # coordinates as numerators with denominator 2^(2D), plus low residue.
    for D in (2,3,4):
        for a,b in ((1,2),(2,1),(3,4)):
            for offset in (0,1,3):
                # Two source slots with letters a,b, one moving location each.
                # This support-limit filter is the physical digit bound.
                if a.bit_count()+b.bit_count()+offset.bit_count()>D: continue
                B=(15,39,74)
                target=(2*a<<B[0])+(b<<B[1])+(b<<B[2])+2*offset
                allowed=[((1<<(v+4))-1)^((1<<(v-2*D))-1) for v in B]
                low=(1<<(2*offset).bit_length())-1
                def decode(x):
                    assert not x&~(low|allowed[0]|allowed[1]|allowed[2])
                    return (x&low,)+tuple((x&m)>>(v-2*D) for v,m in zip(B,allowed))
                def encode(t):
                    return t[0]+sum(k<<(v-2*D) for k,v in zip(t[1:],B))
                def mark_ok(x):
                    # An arbitrary homogeneous symmetric mark system, with
                    # unrelated lower arities/offsets, and every (a,b;r).
                    if x.bit_count()>D: return False
                    rho,*letters=decode(x)
                    present=sorted(t for t in letters if t)
                    if len(present)==2:
                        return present[0]!=present[1] and (
                            (present==[z<<(2*D) for z in sorted((a,b))] and rho==offset)
                            or (sum(present)+rho)%3==0)
                    return len(present)<=1 and (sum(present)+rho)%5!=1
                source=splits(target,D)
                yes={(x,y) for x,y in source if mark_ok(x) and mark_ok(y)}
                fixed=0
                for x,y in yes:
                    def sw(v):
                        rho,s,t,u=decode(v); return encode((rho,s,u,t))
                    image=tuple(sorted((sw(x),sw(y))))
                    assert image in yes
                    fixed += image==(x,y)
                assert fixed==1 and len(yes)%2
                checks['separated_targets']+=1; checks['source_pairs']+=len(source)
                checks['accepted_pairs']+=len(yes)
        splits.cache_clear()
    return {'dense_targets':trials,'forward_integer_reps':pairs,**checks}


if __name__=='__main__':
    result={'four_slot_parity':[parity_templates(2,3),parity_templates(3,1)],
            'complement_swap_counts':{k:four_way(k) for k in range(3,8)},
            'all_lower_arity_models':involution_tests(),'physical':physical_checks()}
    print(json.dumps(result,indent=2))
