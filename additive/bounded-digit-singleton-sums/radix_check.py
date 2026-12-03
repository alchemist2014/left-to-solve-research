"""Exact general-base token ancestry and three-slot, six-center tests."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json


def digits(v,B):
    out=[]
    while v:
        v,r=divmod(v,B)
        out.append(r)
    return out


def atoms(v,B):
    return tuple(i for i,c in enumerate(digits(v,B)) for _ in range(c))


def inverse(target,B,d):
    initial=atoms(target,B)
    if len(initial)>2*d: return set()
    answers=set()
    seen={initial}
    frontier={initial}
    while frontier:
        new=set()
        for state in frontier:
            freq=Counter(state)
            positions=sorted(freq)
            if all(c<=2*(B-1) for c in freq.values()):
                choices=[range(max(0,freq[i]-B+1), min(freq[i],B-1)+1) for i in positions]
                for left in product(*choices):
                    if sum(left)>d or len(state)-sum(left)>d: continue
                    x=sum(c*B**i for i,c in zip(positions,left))
                    if x<=target-x: answers.add((x,target-x))
            if len(state)+B-1<=2*d:
                for i in positions:
                    if not i: continue
                    s=list(state); s.remove(i); s.extend([i-1]*B)
                    key=tuple(sorted(s))
                    if key not in seen: new.add(key)
        seen|=new; frontier=new
    return answers


def dense():
    out=[]
    for B,e in ((2,9),(3,6),(4,5),(5,4),(6,4)):
        total=B**e
        for d in (2,3,4):
            A=[x for x in range(total) if len(atoms(x,B))<=d]
            reps=Counter(x+y for x,y in combinations_with_replacement(A,2) if x+y<total)
            for t in range(total):
                got=inverse(t,B,d)
                assert len(got)==reps[t]
                assert all(x+y==t and len(atoms(x,B))<=d and len(atoms(y,B))<=d for x,y in got)
            out.append({'B':B,'d':d,'targets':total,'actual_integer_pairs':sum(reps.values())})
    return out


def separated():
    out=[]
    # Unequal, increasing center gaps. Six varying centers in three slots.
    centers=((16,40),(75,123),(180,245))
    for B in (2,3,4,5):
        for d in (4,5):
            for a,b,r in [((1,1),(1,0),1),((0,1),(1,1),0)]:
                target=2*r+sum(x*B**p for s,coordinates in zip(centers,
                           (tuple(2*v for v in a),b,b)) for p,x in zip(s,coordinates))
                source=inverse(target,B,d)
                def decode(v):
                    coords=list(digits(v,B)); low=0
                    groups=[[0,0] for s in centers]
                    for i,c in enumerate(coords):
                        if not c: continue
                        if i < 3:
                            low+=c*B**i; continue
                        found=[(s,j,i-(p-2*d)) for s,row in enumerate(centers)
                               for j,p in enumerate(row) if p-2*d<=i<=p+1]
                        assert len(found)==1
                        s,j,k=found[0]; groups[s][j]+=c*B**k
                    return low,tuple(map(tuple,groups))
                def encode(item):
                    low,groups=item
                    return low+sum(u*B**(p-2*d) for points,row in zip(centers,groups)
                                   for p,u in zip(points,row))
                A=tuple(v*B**(2*d) for v in a); C=tuple(v*B**(2*d) for v in b)
                def inside(v):
                    rho,groups=decode(v)
                    types=sorted(t for t in groups if any(t))
                    if len(types)>2: return False
                    if len(types)==2:
                        return types[0]!=types[1] and ((types==sorted((A,C)) and rho==r)
                                or (sum(map(sum,types))+rho)%5==0)
                    return (sum(map(sum,types))+rho)%3!=1
                ok={(x,y) for x,y in source if inside(x) and inside(y)}
                def swap(v):
                    low,(s,t,u)=decode(v); return encode((low,(s,u,t)))
                fixed=[]
                for p in ok:
                    image=tuple(sorted(map(swap,p)))
                    assert image in ok
                    if p==image: fixed.append(p)
                assert len(fixed)==1 and len(ok)%2
                out.append({'B':B,'d':d,'offset':r,'physical_source_pairs':len(source),
                            'qualifying_pairs':len(ok)})
    return out


if __name__=='__main__':
    print(json.dumps({'dense':dense(),'three_two_coordinate_slots':separated()},indent=2))
