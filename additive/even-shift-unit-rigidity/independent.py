"""Global modular subset-support test, without interlacing or slack inverses."""
import json
from itertools import combinations,product


def physical_table(t, low_width, depth):
    modulus=low_width*(1<<depth)+t
    valid=[()]
    totals=[]
    for l in range(1,depth+1):
        width=low_width*(1<<(depth-l))
        k=1<<(l-1)
        extended=[]
        for coins in valid:
            for rank in range(1,k+1,2):
                for off in range(t+1):
                    a=rank*width+off
                    if 2*a>=modulus:
                        continue
                    new=coins+(a,)
                    # Recompute the entire modular support of these coins. Every
                    # circular spacing must admit the literal binary lower part.
                    starts=sorted(sum(s)%modulus for r in range(l+1) for s in combinations(new,r))
                    if all(b-a>=width for a,b in zip(starts,starts[1:]+[modulus])):
                        extended.append(new)
        valid=extended
        odd=[c for c in valid if c[-1]!=width and any(a%2 for a in c)]
        totals.append([len(valid),sum(c[-1]!=width for c in valid),len(odd)])
        if t==10 and l==4:
            norm=lambda a: divmod(a,width)
            assert {tuple(norm(a) for a in c) for c in odd}=={
                ((8,4),(4,2),(2,1),(1,1)),((8,4),(4,3),(6,3),(5,3)),((8,4),(4,3),(6,4),(5,3))}
    return totals


def main():
    rows={str(t):physical_table(t,max(t+1,16) if t==10 else 2*t,5) for t in [2,4,8,10]}
    assert rows['10']==[[5,4,2],[15,10,7],[26,11,8],[32,6,3],[35,3,0]]
    print(json.dumps(rows,indent=2))

if __name__=='__main__':
    main()
