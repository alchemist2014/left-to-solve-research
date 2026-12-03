"""Count literal two-mark pairs and every positive two-atom encoding on fixed S-unit targets."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
import json


def smooth(bound):
    vals=[]
    p=1
    while p<=bound:
        q=p
        while q<=bound:
            vals.append(q)
            q*=3
        p*=2
    return sorted(vals)


def main():
    exponents=[(4,2),(7,4),(8,5),(11,7),(14,9),(19,12),(24,15),
               (20,5),(23,3),(29,4),(8,13),(9,17)]
    cap=max(2**a+3**b for a,b in exponents)
    atoms=smooth(cap)
    enc=defaultdict(list)
    enc[0].append(())
    for x in atoms:
        enc[x].append((x,))
    for x,y in combinations_with_replacement(atoms,2):
        if x+y<=cap:
            enc[x+y].append((x,y))
    rows=[]
    for a,b in exponents:
        s,t=2**a,3**b
        target=s+t
        pairs=split=mixed=both=0
        for x,fx in enc.items():
            y=target-x
            if x>y or y not in enc:
                continue
            pairs+=1
            has_split=has_mixed=False
            for v in fx:
                for w in enc[y]:
                    tokens=v+w
                    assert sum(tokens)==target
                    can_assign=any(sum(c)==s for k in range(1,len(tokens))
                                   for c in combinations(tokens,k))
                    if can_assign:
                        split+=1
                        has_split=True
                    else:
                        mixed+=1
                        has_mixed=True
            both+=has_mixed and has_split
        assert pairs>0 and split>0
        rows.append(dict(pow2=a,pow3=b,literal_pairs=pairs,split_atom_encodings=split,
                         nonsplitting_atom_encodings=mixed,pairs_admitting_both=both))
    return dict(primes=[2,3],tokens_per_mark=2,all_smooth_atoms_to_largest_target=len(atoms),
                target_rows=rows)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
