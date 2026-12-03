"""Exact relation-tree candidate generation for small bounded-ratio examples.

The parameter code works with exact rational vertices. Full-dimensional branches
use the proved six-singleton bound. Rank-one leaves are emitted without deciding
whether their unique forced event sequence is infinite.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from heapq import heappush, heappop
from math import ceil, lcm
import json
import argparse


def rref(rows):
    m = [list(map(F,row)) for row in rows]
    if not m:
        return ()
    index = 0
    for c in range(len(m[0])):
        pivot = next((i for i in range(index,len(m)) if m[i][c]), None)
        if pivot is None:
            continue
        m[index], m[pivot] = m[pivot], m[index]
        p = m[index][c]
        m[index] = [v/p for v in m[index]]
        for i,row in enumerate(m):
            if i != index and row[c]:
                m[i] = [v-row[c]*w for v,w in zip(row,m[index])]
        index += 1
    return tuple(map(tuple,m[:index]))


def parameter(rows,n,R):
    # Coordinates e1,...,en,margin followed by affine RHS. A positive
    # margin witnesses the strict ordering. Pick an exact feasible vertex.
    eq = [(*row,0,0) for row in rows] + [(1,)+(0,)*n+(1,)]
    inequalities = []
    for i in range(n-1):
        row = [0]*(n+2)
        row[i],row[i+1],row[-2] = -1,1,-1
        inequalities.append(row)
    top = [0]*(n+2)
    top[n-1],top[-1] = -1,-R
    inequalities.append(top)
    inequalities.extend([(0,)*n+(1,0),(0,)*n+(-1,-1)])
    eq = rref(eq)
    for active in combinations(inequalities,n+1-len(eq)):
        sol=rref([*eq,*active])
        if len(sol)!=n+1 or any(
                row[c]!=(c==i) for i,row in enumerate(sol) for c in range(n+1)):
            continue
        point=tuple(row[-1] for row in sol)
        if point[-1]>0 and all(
                sum(a*b for a,b in zip(row[:-1],point))>=row[-1] for row in inequalities):
            return point[:-1]
    return None


def quotient(rows,word):
    v=list(word)
    for row in rows:
        pivot=next(i for i,x in enumerate(row) if x)
        k=v[pivot]
        if k:
            v=[x-k*y for x,y in zip(v,row)]
    return tuple(v)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def grade(word,weights):
    return sum(a*b for a,b in zip(word,weights))


def reconstruct(rows,weights,stop=None):
    # Keep one concrete nonnegative word per quotient event and enough
    # operand words to exhibit an actual representation obstruction.
    n=len(weights)
    unit=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    labels={quotient(rows,w) for w in unit}
    heap=[]
    events={}
    marks=[]
    def schedule(key,w,pair):
        if key not in events:
            heappush(heap,(grade(w,weights),key))
            events[key]=(w,[])
        if pair is not None:
            events[key][1].append(pair)
    for w in unit:
        schedule(quotient(rows,w),w,None)
    steps=0
    while heap:
        if stop is not None and steps>=stop:
            return "undecided",[]
        _,key=heappop(heap)
        w,pairs=events.pop(key)
        steps+=1
        single=key in labels
        if len(pairs)>(1 if single else 2):
            return "conflict",sorted({v for pair in pairs[:2 if single else 3] for v in pair})
        if len(pairs)==(0 if single else 1):
            marks.append((key,w))
            for k,v in marks:
                schedule(add(key,k),add(w,v),(w,v))
    return "finite",[(0,)*n]+[w for k,w in marks]


def words(n,degree):
    if n==0:
        yield ()
        return
    for v in range(degree+1):
        for suffix in words(n-1,degree-v):
            yield (v,*suffix)


def tree(n,R):
    assert 1<=n<=9 and R>=1
    pending=[()]
    seen=set()
    leaves=set()
    stats=Counter()
    while pending:
        rows=pending.pop()
        if rows in seen:
            continue
        seen.add(rows)
        weights=parameter(rows,n,R)
        if weights is None:
            continue
        if len(rows)==n-1:
            leaves.add(weights)
            continue
        kind,out=reconstruct(rows,weights)
        stats[kind]+=1
        equations=set()
        if kind=="conflict":
            for u in out:
                # A new expression v of this same physical operand satisfies
                # |v|_1<=R|u|_1 since all positive labels lie in [1,R].
                for v in words(n,ceil(R*sum(u))):
                    relation=quotient(rows,sub(u,v))
                    if any(relation):
                        equations.add(relation)
        else:
            total_words={}
            for u,v in combinations_with_replacement(out,2):
                w=add(u,v)
                total_words[quotient(rows,w)]=w
            for u,v in combinations(total_words,2):
                equations.add(sub(u,v))
        for eq in equations:
            extended=rref([*rows,eq])
            if extended not in seen:
                pending.append(extended)
    return stats,sorted(leaves)


def report():
    results=[]
    for n,R in [(2,3),(3,2)]:
        stats,leaves=tree(n,F(R))
        classification=Counter()
        for p in leaves:
            # A test of these small examples, independent of the termination
            # argument for the tree; leave a bounded simulation undecided.
            rows=rref([tuple(-p[i] if j==0 else int(j==i) for j in range(n))
                       for i in range(1,n)])
            status,_=reconstruct(rows,p,stop=250)
            classification[status]+=1
        results.append(dict(positive_labels=n,ratio=R,internal=dict(stats),
                            leaves=len(leaves),sample_external_replay=dict(classification),
                            normalized_supports=[[str(x) for x in p] for p in leaves]))
    # A generic rank-two finite node with five positive singleton labels.
    # e=(a,b,2a,a+b,2b); for 1<b/a<2 they are strictly in this order.
    rows=rref([(-2,0,1,0,0),(-1,-1,0,1,0),(0,-2,0,0,1)])
    point=parameter(rows,5,4)
    assert point is not None
    status,marks = reconstruct(rows,point)
    assert status=="finite" and len(marks)==3
    return dict(examples=results,finite_rank_two_node=dict(
        test_weight=[str(v) for v in point],marks=len(marks),positive_labels=5))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-singletons",type=int,help="including the zero sum, at most ten")
    parser.add_argument("--ratio",type=F,help="rational upper bound on the positive label ratio")
    args=parser.parse_args()
    if args.max_singletons is None and args.ratio is None:
        output=report()
    else:
        if args.max_singletons is None or args.ratio is None:
            parser.error("supply both --max-singletons and --ratio")
        if not 0<=args.max_singletons<=10 or args.ratio<1:
            parser.error("require 0 <= max-singletons <= 10 and ratio >= 1")
        output=[]
        for r in range(1,args.max_singletons):
            stats,leaves=tree(r,args.ratio)
            output.append(dict(positive_labels=r,internal_nodes=dict(stats),
                candidate_supports=[[str(x) for x in p] for p in leaves]))
    print(json.dumps(output,indent=2))


if __name__=="__main__":
    main()
