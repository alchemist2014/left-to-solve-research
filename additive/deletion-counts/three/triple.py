"""Failure test for three exterior marks and three excessive noncentral sums.
The kernel routine is from the earlier two-exterior rank calculation.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, lcm, gcd
import json

def kernel(n, equations):
    """Return an integral basis over Q of the homogeneous solution space."""
    pivots = []
    free = set(range(n))
    for row in equations:
        v = list(map(Fraction, row))
        for j, u in pivots:
            if v[j]:
                v = [x - v[j] * y for x, y in zip(v, u)]
        if any(v):
            j = next(i for i in range(n) if v[i])
            free.remove(j)
            pivots.append((j, [x / v[j] for x in v]))
    basis = []
    for k in sorted(free):
        v = [0] * n
        v[k] = 1
        for j, u in reversed(pivots):
            v[j] = -sum(a*x for a,x in zip(u, v))
        den = lcm(*(x.denominator for x in v))
        sol = tuple(int(x*den) for x in v)
        assert all(sum(a*x for a,x in zip(row,sol)) == 0 for row in equations)
        basis.append(sol)
    return basis

def equation(i,j,m=None):
    row = [0]*13
    row[i] += 1
    row[j] += 1
    if m is not None:
        row[m] -= 2
    return row

def supports(F,O):
    mate = dict(zip(F,reversed(F)))
    for U in combinations(F,6):
        E = sorted(U+O)
        m = E[4]
        partner = dict(zip(E,reversed(E)))
        # Changing the sum shifts every common mark's partner in the same direction.
        if (all(partner[x]>mate[x] for x in U) or
                all(partner[x]<mate[x] for x in U)):
            eqs = [equation(x,y,m) for x,y in partner.items() if x<y]
            yield m, set(U), partner, eqs

def examine(O, equations, counts, survivors):
    basis = kernel(13, equations)
    if not basis:
        counts["zero_space"] += 1
        return
    if len(basis)!=1:
        raise AssertionError(("unresolved dimension",len(basis),O,equations))
    z = basis[0]
    if len(set(z))<13:
        counts["equal_marks"] += 1
        return
    if any(-z[i] in z for i in O):
        counts["exterior_mate"] += 1
        return
    if z[0]>z[-1]:
        z = tuple(-x for x in z)
    if any(x>=y for x,y in zip(z,z[1:])):
        counts["wrong_order"] += 1
        return
    # Compute every positive difference on a primitive translated generator.
    scale = gcd(*(y-z[0] for y in z))
    assert (-2*z[0]) % scale == 0
    A = tuple((y-z[0])//scale for y in z)
    d = Counter(y-x for x,y in combinations(A,2))
    multiplicity = max(d.values())
    h = min(v for v in d if d[v]==multiplicity)
    starts = tuple(x for x in A if x+h in A)
    if multiplicity<=6:
        raise AssertionError(("possible counterexample",A,O,equations))
    counts["excess_difference_"+str(multiplicity)] += 1
    survivors.append(dict(A=A,s=(-2*z[0])//scale,h=h,starts=starts))

def run():
    counts, totals = Counter(), Counter()
    last = []
    for O in combinations(range(13),3):
        F = tuple(i for i in range(13) if i not in O)
        center = [equation(i,j) for i,j in zip(F,reversed(F)) if i<j]
        rows = sorted(supports(F,O),key=lambda row:row[0])
        totals["placements"] += 1
        totals["candidate_rows"] += len(rows)
        later = [set() for row in rows]
        for i,j in combinations(range(len(rows)),2):
            m,U,p,_ = rows[i]
            l,V,q,_ = rows[j]
            if m==l or len(U&V)>3:
                continue
            if all(p[x]<q[x] for x in p.keys()&q.keys()):
                later[i].add(j)
                totals["compatible_pairs"] += 1
        for i,next_rows in enumerate(later):
            for j in sorted(next_rows):
                for k in sorted(next_rows & later[j]):
                    triple = (rows[i],rows[j],rows[k])
                    U,V,W = [r[1] for r in triple]
                    if U&V&W:
                        continue
                    totals["covered_core_"+str(len(U|V|W))] += 1
                    equations = center+[e for row in triple for e in row[3]]
                    examine(O,equations,counts,last)
    totals["solved"] = sum(counts.values())
    totals["unfiltered_row_choices"] = comb(13,3)*comb(10,6)
    assert totals["solved"] == totals["covered_core_9"]+totals["covered_core_10"]
    return dict(totals=totals, outcomes=counts, difference_witnesses=last)

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
