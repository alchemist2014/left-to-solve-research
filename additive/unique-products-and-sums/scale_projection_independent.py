"""Exact exceptions to a rank-two formal obstruction for s>T[-1]."""
from fractions import Fraction
from heapq import heappush, heappop
from itertools import chain
from math import gcd
import json


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def formal_conflict(labels,minimum):
    # This grading orders events, without identifying any distinct group points.
    grading_s=minimum+1
    events={}
    heap=[]
    def query(w,pair=None):
        if w not in events:
            events[w]=[]
            heappush(heap,(w[0]*grading_s+w[1],w))
        if pair is not None:
            events[w].append(pair)
    for w in labels:
        query(w)
    marks=[]
    while heap:
        _,w=heappop(heap)
        pairs=events.pop(w)
        if len(pairs)>(1 if w in labels else 2):
            return w,pairs[:2 if w in labels else 3]
        if len(pairs)==(0 if w in labels else 1):
            marks.append(w)
            for z in marks:
                query(add(w,z),(w,z))
    raise ValueError("a finite formal model needs its own sumset test")


def exceptions(labels,operands,limit):
    # To represent x*s+y, each formal label costs at least s. With s>limit
    # all alternative words have at most x+floor(max(y,0)/limit) letters.
    result=set()
    longest=max(x+max(y,0)//limit for x,y in operands)
    words={(0,0)}
    layers=[words]
    for _ in range(longest):
        words={add(w,e) for w in words for e in labels}
        layers.append(words)
    for x,y in operands:
        cutoff=x+max(y,0)//limit
        for xp,yp in set().union(*layers[:cutoff+1]):
            if xp!=x:
                s=Fraction(yp-y,x-xp)
                if s>limit:
                    result.add(s)
    return sorted(result)


def scalar_failure(s,offsets,remote):
    # Independent dense integer recurrence, advancing to the next weight;
    # future pairs are scheduled via newly forced marks, no cutoffs by degree.
    a,b=s.numerator,s.denominator
    labels={a+t*b for t in offsets}
    if remote:
        labels.add(2*a-b)
    g=0
    for v in labels:g=gcd(g,v)
    labels={v//g for v in labels}
    marks=[]
    pending={}
    limit=max(labels)
    x=1
    while x<=limit:
        r=pending.pop(x,0)
        if r>(1 if x in labels else 2):
            return {"at":x,"primitive_labels":sorted(labels),"marks":len(marks)}
        if r==(0 if x in labels else 1):
            marks.append(x)
            for m in marks:
                z=x+m
                pending[z]=pending.get(z,0)+1
            limit=max(limit,2*x)
        if x>100000 or len(marks)>5000:
            raise RuntimeError(f"unresolved {s}, {offsets}, {remote}")
        x+=1
    raise ValueError(f"finite model {s}, {offsets}, {remote}")


def run(offsets,remote):
    labels={(1,t) for t in offsets}
    if remote:labels.add((2,-1))
    total,pairs=formal_conflict(labels,offsets[-1])
    operands=set(chain.from_iterable(pairs))
    slopes=exceptions(labels,operands,offsets[-1])
    runs=[{"s":str(s),**scalar_failure(s,offsets,remote)} for s in slopes]
    operand_bound=max(j+Fraction(max(k,0),offsets[-1]) for j,k in operands)
    exact_bound=max((Fraction(x["at"],x["primitive_labels"][0]) for x in runs),default=Fraction(0))
    assert operand_bound<=9 and exact_bound<=9
    return dict(offsets=list(offsets),remote=remote,conflict_total=total,conflict_pairs=pairs,
                num_slopes=len(runs),largest_failure=max((x["at"] for x in runs),default=0),
                operand_bound_in_least_mark_units=str(operand_bound),
                exact_bound_in_least_mark_units=str(exact_bound),
                slopes=runs)


if __name__=="__main__":
    seq=(0,1,2,3,5,7,12)
    prefixes=[seq[:j] for j in range(2,len(seq)+1)]
    prefixes.extend(((0,1,2,4),(0,1,2,3,6),(0,1,2,3,5,8)))
    table=[run(t,r) for t in sorted(prefixes,key=lambda x:(len(x),x))
           for r in (False,True)]
    print(json.dumps(dict(cases=table,number_of_cases=len(table),
            total_exact_exceptions=sum(row['num_slopes'] for row in table),
            five_label_subtotal=sum(row['num_slopes'] for row in table
                                    if len(row['offsets'])+int(row['remote'])>=5),
            largest_failure=max(row['largest_failure'] for row in table)),indent=2))
