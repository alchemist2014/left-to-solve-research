from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path

def capped(A):
    d=Counter(x-y for x,y in combinations(sorted(A,reverse=True),2))
    return all(v<=2 for v in d.values())

def sidon(A):
    sums=[x+y for x,y in combinations_with_replacement(A,2)]
    return len(set(sums))==len(sums)

def obstruct(R,z,w):
    for u,v in ((z,w),(w,z)):
        if v==5*u and abs(3*u) in R:
            return "ratio_5"
        if 3*v==-5*u and abs(2*u-v) in R and 2*abs((u+v)//2)==abs(u+v) and abs((u+v)//2) in R:
            return "ratio_minus_5_over_3"
    return ""

def has_orientation(R,z,w):
    return any(sidon([x*t for x,t in zip(R,sgn)]+[z,w]) for sgn in product((1,-1), repeat=len(R)))

def optimum_gain(R,z,w,center):
    for signs in product((1,-1),repeat=len(R)):
        chosen=[t*x for t,x in zip(signs,R)]
        if center and sidon(chosen+[0,z,w]):
            return True
        if any(sidon(chosen+[-x,z,w]) for x in chosen):
            return True
    return False

def extend(R,z,w,k):
    R=list(R)
    while len(R)<k:
        R.append(4*max([abs(z),abs(w)]+R)+1)
    return R

N=12
total=Counter()
signatures={}
for q in range(1,5):
    for radii in combinations(range(1,N+1),q):
        base=list(radii)+[-x for x in radii]
        if not capped(base): continue
        O=[x for x in range(-N,N+1) if x and abs(x) not in radii]
        for z,w in combinations(O,2):
            if z==-w or not capped(base+[z,w]): continue
            failure=obstruct(radii,z,w)
            assert has_orientation(radii,z,w)==(not failure), (radii,z,w)
            total[q,failure or "success"]+=1
            forb=[int((m in base)) for m in (2*z-w,2*w-z)]
            spec=(failure,sum(forb),int((z+w)%2==0 and (z+w)//2 in base),
                  sum(any(x+y==t for x,y in combinations(base,2)) for t in (2*z,z+w,2*w)))
            signatures.setdefault(str(spec),(radii,z,w))
            for center in (False,True):
                if center and not capped(base+[0,z,w]): continue
                if failure:
                    assert not optimum_gain(radii,z,w,center), (radii,z,w,center)
witnesses={}
for name,(R,z,w) in dict(signatures,explicit_first=([3],1,5),explicit_second=([1,11],3,-5)).items():
    R=extend(R,z,w,9)
    A=R+[-x for x in R]+[z,w]
    assert capped(A)
    for center in (False,True):
        if center and not capped(A+[0]): continue
        result=optimum_gain(R,z,w,center)
        assert result==(not obstruct(R,z,w))
        witnesses[name+f" center={center}"]={"radii":R,"z":z,"w":w,"extends":result}
print(json.dumps({"interval_radius":N, "bounded_transversal_counts":[[q,k,v] for (q,k),v in sorted(total.items())],"rank_nine":witnesses},indent=2))
