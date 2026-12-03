"""Enumerate cyclic masks two ways; test exact remote insertions for allowed targets."""
import json
from itertools import combinations


def rotate(bits, t, m):
    t %= m
    return ((bits << t) | (bits >> (m-t))) & ((1<<m)-1)


def positions(bits):
    while bits:
        low=bits & -bits
        yield low.bit_length()-1
        bits -= low


def mask_of_differences(bits, m):
    out=0
    for x in positions(bits):
        out |= rotate(bits, -x, m)
    return out


def maximal_witness(mask, m):
    """Find a clique realizing every allowed color, enumerating maximal cliques through zero."""
    adjacency=[rotate(mask ^ 1, x, m) for x in range(m)]
    def search(used, candidates, excluded):
        if mask_of_differences(used,m)==mask:
            return used
        if not candidates:
            return None
        if mask_of_differences(used | candidates,m) & mask != mask:
            return None
        pivot=max(positions(candidates|excluded), key=lambda i:(adjacency[i]&candidates).bit_count())
        for i in positions(candidates & ~adjacency[pivot]):
            found=search(used|1<<i,candidates&adjacency[i],excluded&adjacency[i])
            if found is not None:
                return found
            candidates ^= 1<<i
            excluded |= 1<<i
        return None
    return search(1, mask^1, 0)


def build(m, u, stop, extra=(), holes=(), seed=(), sparse_deletions=False):
    permitted=mask_of_differences(u,m)
    allowed_classes=set(positions(permitted))
    representatives={r:next(j for j in positions(u) if (j+r)%m in set(positions(u))) for r in allowed_classes}
    def allowed(n):
        # Delete infinite sparse intervals beyond the finite forbidden values.
        removed=sparse_deletions and n>=32 and n%(1<<(n.bit_length()-1))<3
        return n in extra or (n%m in allowed_classes and n not in holes and not removed)
    marks=list(sorted(seed))
    def diffs():
        return [y-x for x,y in combinations(marks,2)]
    initial=diffs()
    assert len(initial)==len(set(initial)) and all(allowed(x) for x in initial)
    old=set(initial)
    for b in range(1,stop+1):
        if not allowed(b) or b in old:
            continue
        r=representatives[b%m]
        biggest=marks[-1] if marks else 0
        x=biggest+max(old|{b})+1
        x+=(r-x)%m
        while not all(allowed(y-z) for z in marks for y in [x,x+b]):
            x+=m
        old.update(y-z for z in marks for y in [x,x+b])
        marks.extend((x,x+b))
        old.add(b)
    ordinary=diffs()
    assert len(ordinary)==len(set(ordinary)) and set(ordinary)==old and all(allowed(x) for x in ordinary)
    assert all((n in old)==allowed(n) for n in range(1,stop+1))
    return len(marks),len(ordinary)


def run():
    records=[];cases=[]
    for m in range(1,17):
        sym=[]
        for i in range(1,m//2+1):
            sym.append((1<<i)|(1<<(-i%m)))
        witnesses={}
        for u in range(1,1<<m,2):
            mask=mask_of_differences(u,m)
            witnesses.setdefault(mask,u)
        realizable=0
        for subset in range(1<<len(sym)):
            mask=1
            for j in positions(subset):
                mask |= sym[j]
            found=maximal_witness(mask,m)
            assert (found is not None)==(mask in witnesses)
            if found is not None:
                assert mask_of_differences(found,m)==mask
                realizable+=1
                if m<=8:
                    for holes in ((),(1,2,6,7,11)):
                        n,d=build(m,found,60,holes=holes)
                        cases.append((n,d))
        records.append(dict(m=m,symmetric_masks_containing_zero=1<<len(sym),realizable=realizable))
    # U={0,1,3} in Z/8. Positions 2 and 6 are compatible with every future mark,
    # but their mutual distance 4 is outside U-U, so it must be witnessed in the seed.
    for holes in ((),(2,5,7)):
        for sparse in (False,True):
            cases.append(build(8,11,100,extra={4},holes=holes,seed=[2,6],sparse_deletions=sparse))
    return dict(periodic_classes=records,constructive_runs=len(cases),distinct_cross_and_seed_differences_checked=sum(d for _,d in cases),
                finite_edit_example=dict(modulus=8,recurrent_residues=[0,1,3],seed=[2,6],extra_distance=4),
                impossible_example=dict(modulus=6,classes=[0,2,3,4]))
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
