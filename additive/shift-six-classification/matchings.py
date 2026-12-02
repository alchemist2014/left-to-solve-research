"""Orbits of matchings that make the differences of a triple and quadruple symmetric."""
from itertools import permutations, combinations
from math import gcd, lcm
from functools import reduce
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from collections import Counter
import json

def match(remaining):
    if not remaining: yield ();return
    i=remaining[0]
    for j in remaining[1:]:
        for pairs in match([v for v in remaining[1:] if v!=j]):
            yield ((i,j),)+pairs

perms=[tuple(4*a[i//4]+b[i%4] for i in range(12)) for a in permutations(range(3)) for b in permutations(range(4))]
X=[sp.Matrix([[1,0,0,0,0]]),sp.Matrix([[0,1,0,0,0]]),sp.Matrix([[-1,-1,0,0,0]])]
Y=[sp.Matrix([[0,0,1,0,0]]),sp.Matrix([[0,0,0,1,0]]),sp.Matrix([[0,0,0,0,1]]),sp.Matrix([[0,0,-1,-1,-1]])]
terms=[x-y for x in X for y in Y]
bad=[a-b for l in (X,Y) for a,b in combinations(l,2)]+[a+b for a,b in combinations(Y,2)]
seen=set(); count=0; survivors=set(); dims={};badprimes=set(); smith_counts=Counter(); torsion_full=set(); torsion_deficient=set()
for pairs in match(list(range(12))):
    if pairs in seen: continue
    count+=1
    for perm in perms:
        seen.add(tuple(sorted(tuple(sorted((perm[i],perm[j]))) for i,j in pairs)))
    m=sp.Matrix.vstack(*(terms[i]+terms[j] for i,j in pairs))
    ker=m.nullspace();rank=m.rank()
    # One invertible maximal minor controls all field rank drops.
    if rank:
        rows=m.T.rref()[1]
        cols=m[list(rows),:].rref()[1]
        determinant=int(m[list(rows),list(cols)].det())
        badprimes.update(sp.factorint(abs(determinant)))
    smith=smith_normal_form(m,domain=sp.ZZ)
    inv=tuple(abs(int(smith[i,i])) for i in range(rank))
    smith_counts[','.join(map(str,inv))]+=1
    coprime6=inv[-1] if inv else 1
    while coprime6%2==0: coprime6//=2
    while coprime6%3==0: coprime6//=3
    if not ker:
        torsion_full.add(coprime6)
        assert coprime6 in (1,5,7)
        continue
    torsion_deficient.add(coprime6)
    assert coprime6==1
    N=sp.Matrix.hstack(*ker)
    blockers=[b for b in bad if (b*N).is_zero_matrix]
    if blockers:
        # Appending any forced row cannot raise rank in characteristic zero;
        # no larger minors can become nonzero over a residue field.
        continue
    dims[len(ker)]=dims.get(len(ker),0)+1
    if len(ker)>1: continue
    vals=[(v*N)[0] for v in X+Y]
    denom=reduce(lcm,[int(x.q) for x in vals],1)
    vals=[int(x*denom) for x in vals]
    step=reduce(gcd,map(abs,vals))
    vals=[x//step for x in vals]
    pair=min((tuple(sorted(s*x for x in vals[:3])),tuple(sorted(s*x for x in vals[3:]))) for s in (-1,1))
    survivors.add(pair)
print(json.dumps(dict(matchings=len(seen),symmetry_orbits=count,exceptional_primes=sorted(badprimes),surviving_dimensions=dims,shapes=sorted(survivors),full_rank_coprime_six_exponents=sorted(torsion_full),deficient_coprime_six_exponents=sorted(torsion_deficient),smith_form_frequencies=smith_counts),indent=2))
