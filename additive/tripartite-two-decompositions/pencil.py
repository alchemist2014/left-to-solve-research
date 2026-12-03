"""Exact maximization for the nonproduct binary 2 by 2 by 2 tensor."""
from itertools import product, combinations_with_replacement
from functools import lru_cache
import json

TYPES=(1,2,3)
def w(x,y,z):
    a,b=x&1,x>>1
    c,d=y&1,y>>1
    e,f=z&1,z>>1
    return (b*c*e + a*d*e + a*c*f)%2

EDGES=[(x-1,y-1,z-1) for x,y,z in product(TYPES,repeat=3) if w(x,y,z)]
PAIR=list(combinations_with_replacement(range(3),2))
BOXES=[(i,j,k) for i,p in enumerate(PAIR) for j,q in enumerate(PAIR)
       for k,r in enumerate(PAIR) if all((x,y,z) in EDGES for x,y,z in product(p,q,r))]
STATES=[s for s in product(range(3),repeat=3) if sum(v>0 for v in s)>=2]
MASKS={s:{i for i,(x,y) in enumerate(PAIR) if s[x] and s[y] and (x!=y or s[x]==2)} for s in STATES}
def legal(x,y,z):
    return all(a not in MASKS[x] or b not in MASKS[y] or c not in MASKS[z] for a,b,c in BOXES)

@lru_cache(None)
def vectors(state,n):
    if sum(state)>n:
        return ()
    # Each nonzero heavy class can absorb all surplus. Otherwise vertices of zero type absorb it.
    heavy=[i for i,v in enumerate(state) if v==2]
    if not heavy or sum(state)==n:
        return (tuple(state),)
    return tuple(tuple(v+(n-sum(state) if i==j else 0) for i,v in enumerate(state)) for j in heavy)

def count(x,y,z):
    return sum(x[i]*y[j]*z[k] for i,j,k in EDGES)
def upper_bound_certificate(profiles):
    """All extremal allocations are affine for n>=6. Certify their cubic residuals."""
    minima = [None] * 4
    number_of_polynomials = identical = 0
    for profile in profiles:
        # At n=7 every heavy coordinate can absorb positive excess, including
        # when all three types are heavy. Keep these choices fixed across n.
        allocations = [vectors(state, 7) for state in profile]
        for chosen in product(*allocations):
            def size_at(state, vector, n):
                return tuple(v + (n - 7 if v > initial else 0)
                             for initial, v in zip(state, vector))
            residual = []
            for n in range(6, 10):
                sizes = [size_at(state, vector, n) for state, vector in zip(profile, chosen)]
                residual.append(3*n*n - 4*n + 2 - count(*sizes))
            differences = []
            while residual:
                differences.append(residual[0])
                residual = [b-a for a,b in zip(residual, residual[1:])]
            if min(differences) < 0:
                raise ValueError((profile, chosen, differences))
            minima = [x if m is None else min(m,x) for m,x in zip(minima,differences)]
            identical += not any(differences)
            number_of_polynomials += 1
    assert identical > 0
    return dict(polynomials=number_of_polynomials, minimum_newton_coefficients=minima,
                identically_sharp=identical, valid_from=6)

def main():
    profiles=[(x,y,z) for x,y,z in combinations_with_replacement(STATES,3) if legal(x,y,z)]
    def maximum(n):
        return max((count(*vs),vs) for s in profiles for vs in product(*(vectors(t,n) for t in s)))
    values={str(n):maximum(n) for n in (2,3,4,5,6,7,8,9,10,11,12,16,25,100)}
    print(json.dumps(dict(entries=EDGES,feasible_profiles=len(profiles),maxima=values,
                          polynomial_certificate=upper_bound_certificate(profiles)),indent=2))
if __name__=='__main__':
    main()
