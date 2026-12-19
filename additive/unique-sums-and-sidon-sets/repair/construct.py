"""Build and audit a grouped-repair ruler. Python 3.10+, standard library.

The indices in groups() name seed marks. Index i >= 0 means p_i. A
negative index -j-1 stands for the mark at signed position -z_j. Order
matters only in the two copies of the unused middle suffix, planted first.
"""
from itertools import combinations, product
from math import gcd
from pathlib import Path
from random import Random
import argparse
import json


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pairs(S):
    return combinations(sorted(S), 2)


def groups(U, H):
    D = U - 2*H
    require(gcd(H, 6) == 1 and H > 0 and D > 4*H, "rank parameters")
    a = (5*H)//14
    # Suffix copies. A one-mark group has no distances and can be omitted.
    if H-a > 1:
        yield "suffix", tuple(range(a, H))
        yield "suffix", tuple(range(H, 2*H-a))

    for i in range(H):
        for offset, x in enumerate((i, 2*H-1-i)):
            length = D-2*H+2*i-offset
            for m in range(length):
                yield "first", (m-length, x, 2*H+m)
    for i,j in product(range(H), repeat=2):
        R = i + (2*j % H) - H
        Z = j + (2*i % H) - H
        yield "four", (-1-D-Z, i, 2*H-1-j, U+R)
    for i in range(H):
        for t in range(2*i-2*H, i-H):
            yield "side", (-1-D-(i-t), i, U+t)
            yield "side", (-1-D-t, 2*H-1-i, U+(i-t))

    for i in range(a):
        for j in range(i+1,H):
            d = 2*j-H
            if d < 0:
                w = -2*H+2*i+2*j
            else:
                u = j - (H+1)//2
                w = i+u+max(i,u)+1
                if w > H:
                    continue
            yield "inner", (-1-D-w, i, j)
            yield "inner", (2*H-1-i, 2*H-1-j, U+w)


def audit(U, H):
    D, a = U-2*H, (5*H)//14
    seen, counts = set(), {}
    for kind, ids in groups(U,H):
        require(len(set(ids)) == len(ids), "repeated index in a group")
        require(min(ids) >= -U-1 and max(ids) <= U+2*H, "rank range")
        counts[kind] = counts.get(kind, 0)+1
        for x,y in pairs(ids):
            require((x,y) not in seen, ("repeated pair", x, y))
            require(x < 2*H and y >= 0, "both endpoints retained on same side")
            seen.add((x,y))
    require(counts.get("suffix", 0) == 2*(H-a>1), "suffix count")
    require(counts["first"] == 2*H*D-2*H*H-3*H, "first triples")
    require(counts["four"] == H*H, "quadruples")
    require(counts["side"] == H*(H+1), "outer triples")
    used = sum(1 for i,j in pairs(range(H)) if i < a and
               (2*j < H or max(2*i+j-(H+1)//2, i+2*j-H-1) < H))
    require(counts.get("inner",0) == 2*used, "inner triples")
    return len(seen)


def singer(q):
    # Search a cubic field where the residue of t has full order modulo
    # scalars. We verify perfect differences directly after constructing P.
    require(q >= 2 and all(q%i for i in range(2, int(q**0.5)+1)), "prime required")
    v = q*q+q+1
    for a,b,c in product(range(1,q), range(q), range(q)):
        if any((a+b*j+c*j*j-j**3)%q == 0 for j in range(q)):
            continue
        x,y,z = 1,0,0
        P = []
        for e in range(v):
            if e and y==z==0:
                break
            if not z:
                P.append(e)
            x,y,z = a*z%q, (x+b*z)%q, (y+c*z)%q
        else:
            require(len(P)==q+1, "seed cardinality")
            mask=bytearray(v)
            for r in P:
                for s in P:
                    if r!=s:
                        mask[(r-s)%v]=1
            require(sum(mask)==v-1,"imperfection")
            return v, P, [a,b,c]
    raise ValueError("no cyclic seed found")


def inventory(P,v,U,H,L):
    # P is sorted. All wrapped targets have exactly one ordered cyclic pair.
    from bisect import bisect_right, bisect_left
    wraps = sum(len(P)-bisect_left(P,v+x-L) for x in P[:bisect_right(P,L)])
    losses = sum(bisect_right(P,x+L)-i-1 for i,x in enumerate(P[:2*H]))
    saved = 0
    cost = 0
    for _, ids in groups(U,H):
        shape = [P[j] if j>=0 else P[j]-v for j in ids]
        if max(shape)-min(shape)>3*L:
            return None
        covered = sum(y-x <= L for x,y in pairs(shape))
        if len(shape) >= 2*covered:
            continue
        saved += covered
        cost += len(shape)
    singles = wraps+losses-saved
    require(singles >= 0,"overlap")
    return dict(old_holes=wraps, new_losses=losses, covered=saved,
                pair_repairs=singles, group_marks=cost,
                net_marks_saved=2*(wraps-singles)+2*H-cost,
                total=len(P)-2*H+2*singles+cost)


def select_cut(seed, v, U, H, L):
    # Compare lifts beginning at a mark. No optimality over all cuts needed.
    candidates=[]
    for i,x in enumerate(seed):
        P=[z-x for z in seed[i:]]+[v+z-x for z in seed[:i]]
        stats=inventory(P,v,U,H,L)
        if stats and stats["net_marks_saved"]>0:
            candidates.append((stats["total"],x,stats,P))
    require(candidates,"no cut with a saving")
    return min(candidates)


def construct(q,U,H):
    audit(U,H)
    v,seed,poly=singer(q)
    L=U*v//len(seed)
    require(3*L < v and 2*(U+2*H+1) <= len(seed),"seed too small")
    n,cut,info,P=select_cut(seed,v,U,H,L)
    marks=P[2*H:]
    diffs={y-x for x,y in pairs(marks)}
    require(len(diffs)==len(marks)*(len(marks)-1)//2,"seed not Sidon")
    missing=set(range(1,L+1))-diffs
    require(len(missing)==info["old_holes"]+info["new_losses"],"hole count")
    reserved=set()
    todo=[]
    for kind, ids in groups(U,H):
        shape=[P[i] if i>=0 else P[i]-v for i in ids]
        G=[x-min(shape) for x in shape]
        if len(G) >= 2*sum(y-x <= L for x,y in pairs(G)):
            continue
        for x,y in pairs(G):
            d=y-x
            require(0<d<=3*L and d not in diffs and d not in reserved,"bad reservation")
            reserved.add(d)
            missing.discard(d)
        todo.append((kind,G))
    require(len(missing)==info["pair_repairs"], "repair count")
    todo.extend(("single",[0,d]) for d in sorted(missing))
    rng=Random(18)
    for kind,G in todo:
        local={y-x for x,y in pairs(G)}
        require(not local & diffs,"occupied internal distance")
        centers=[a-g for a in marks for g in G]
        # Draw reproducible candidates, then use the proof's exhaustive fallback.
        for trial in range(32*n**3+100):
            if kind=="suffix":
                t=3*(max(marks)+v+1)
            elif trial < 100:
                t=rng.randrange(4*n**3)
            else:
                t=trial-100
            cross={abs(t-c) for c in centers}
            if len(cross)==len(centers) and min(cross)>3*L and cross.isdisjoint(diffs):
                break
            require(kind!="suffix","unexpected copy collision")
        else:
            raise ValueError("placement failed")
        marks.extend(t+g for g in G)
        diffs.update(cross)
        diffs.update(local)
    require(len(marks)==n and len(diffs)==n*(n-1)//2,"final cardinality")
    run=0
    while run+1 in diffs:
        run+=1
    require(run>=L,"short final run")
    return dict(q=q,v=v,polynomial_abc=poly,cut=cut,U=U,H=H,L=L,**info,
                run=run,diameter=max(marks)-min(marks),
                marks=sorted(x-min(marks) for x in marks))


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--build", type=Path, help="write the example JSON")
    args=parser.parse_args()
    tests=edges=0
    for h in range(1,104):
        if gcd(h,6)==1:
            for u in [6*h+1, 7*h+4, 9*h, 11*h+7]:
                edges+=audit(u,h)
                tests+=1
    print("Passed",tests,"rank tests with",edges,"distinct-pair checks.")
    if args.build:
        answer=construct(1013,32,5)
        print({k:v for k,v in answer.items() if k!="marks"})
        args.build.write_text(json.dumps(answer,indent=2)+"\n")
