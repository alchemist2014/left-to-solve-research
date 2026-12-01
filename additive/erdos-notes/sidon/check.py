"""Independent finite checks of the Sidon insertion and gap statements."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, gcd
from functools import reduce
import json


def pair_sums(a):
    return [x+y for x,y in combinations_with_replacement(a,2)]


def sidon(a):
    sums = pair_sums(a)
    return len(sums) == len(set(sums))


def insertion_audit():
    counts = Counter()
    exceptions = []
    for n in range(1,17):
        domain = set(range(1,n+1))
        for size in range(1,n+1):
            for a in combinations(range(1,n+1),size):
                if not sidon(a):
                    continue
                counts['sidon_sets'] += 1
                addable = {x for x in domain.difference(a) if sidon((*a,x))}
                if not addable and len(a)>1 and reduce(gcd,(x-a[0] for x in a))>1:
                    exceptions.append([n,list(a)])
                for d in range(2,n+2):
                    residues = {x%d for x in a}
                    triple = {(x+y-z)%d for x in residues for y in residues for z in residues}
                    for t in set(range(d))-triple:
                        counts['missing_residue_checks'] += 1
                        hits = [x for x in domain if x%d==t and x not in addable]
                        degrees = Counter(x%(2*d) for x in a)
                        imbalance = sum((degrees[i]-degrees[(2*t-i)%(2*d)])**2
                                        for i in range(2*d) if i<(2*t-i)%(2*d))
                        used_diffs = sum(c*(c-1)//2 for c in degrees.values())
                        assert 2*len(hits) <= 2*used_diffs + size - imbalance
                        assert used_diffs <= (n-1)//(2*d)
                    if len(residues)!=1:
                        continue
                    r, = residues
                    outside = {x for x in domain if x%d!=r}
                    e = sum((x-a[0])//d%2==0 for x in a)
                    predicted = len(outside)-(e*(size-e) if d%2==0 else 0)
                    assert len(addable & outside)==predicted
                    counts['one_class_checks'] += 1
    assert exceptions == [[3,[1,3]]]
    return dict(counts, nonprimitive_maximal_sets=exceptions)


def singer(p):
    """Enumerate powers of x on the projective plane over the prime field."""
    v = p*p+p+1
    for a,b,c in product(range(1,p),range(p),range(p)):
        if any((i**3+c*i*i+b*i+a)%p==0 for i in range(p)):
            continue
        x,y,z = 1,0,0
        line = []
        for i in range(v):
            if z==0:
                line.append(i)
            x,y,z = -a*z%p,(x-b*z)%p,(y-c*z)%p
            if y==z==0:
                break
        if i+1==v:
            assert len(line)==p+1
            diffs = [(i-j)%v for i in line for j in line if i!=j]
            assert sorted(diffs)==list(range(1,v))
            return v,line
    raise ValueError(p)


def cyclic_error(parent,v):
    """Largest excess in any cyclic interval, in units of 1/v."""
    selected = set(parent)
    prefix = [0]
    for i in range(v):
        prefix.append(prefix[-1]+v*(i in selected)-len(parent))
    assert prefix[-1]==0
    return max(prefix)-min(prefix)


def gap_checks(parent, child,v,error):
    k,s = len(parent),len(child)
    sums = sorted(pair_sums(child))
    assert len(set(sums))==len(sums)
    energy = sum((b-a)**2 for a,b in zip(sums,sums[1:]))
    start,diam = min(child),max(child)-min(child)
    lower,scale = Fraction(0),1
    while scale<=diam:
        m = sum(x-start<2*scale for x in child)
        lower += Fraction(scale**2,1+m*(m+1)//2)
        scale *= 2
    assert energy>=lower
    first = ceil(Fraction(max(error,v),k))
    levels = (diam//first).bit_length()
    assert 7*k*k*energy>=levels*v*v
    return levels


def gap_audit():
    records = []
    for p in [2,3,5,7,11,17,31,47]:
        v,parent = singer(p)
        error = cyclic_error(parent,v)
        if p<=7:
            shifts = range(v)
        else:
            shifts = [0,1,v//3,v//2,v-1]
        checks,best_levels = 0,0
        imbalance = [sum(1 if (x+j)%v%2==0 else -1 for x in parent) for j in range(v)]
        parity_balance = min(map(abs,imbalance))
        assert parity_balance == len(parent)%2
        assert sum(f*f for f in imbalance) == v*(len(parent)-1)+1
        if p <= 7:
            total_odd_sums = sum(sum(y%2 for y in pair_sums([(x+j)%v for x in parent]))
                                 for j in range(v))
            assert 4*total_odd_sums == v*v-1
        for shift in shifts:
            rotated = sorted((x+shift)%v for x in parent)
            if p<=7:
                children = (b for n in range(2,len(parent)+1) for b in combinations(rotated,n))
            else:
                children = [rotated,rotated[::2],rotated[1::3],rotated[2:-2]]
            for child in children:
                best_levels = max(best_levels,gap_checks(rotated,child,v,error))
                checks += 1
        records.append(dict(p=p,v=v,subsets_with_rotation=checks,
                            max_certified_scales=best_levels,cyclic_error=str(Fraction(error,v)),
                            best_parity_imbalance=parity_balance))
    return records


if __name__ == '__main__':
    print(json.dumps(dict(insertion=insertion_audit(),gaps=gap_audit()),indent=2))
