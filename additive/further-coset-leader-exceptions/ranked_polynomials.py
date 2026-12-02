"""Compute exceptional-offset quadratics for any requested initial rank."""
import argparse
from fractions import Fraction
from functools import cache
from math import comb
import json


def population(weight):
    return (comb(weight+2,2)*2**(weight-1)
            + (2**(weight//3) if weight%3==0 else 0))//3


@cache
def compositions(n):
    if n==0:
        return [()]
    return [(j,)+rest for j in range(1,n+1) for rest in compositions(n-j)]


@cache
def blocks(n):
    return [(a,evens) for a in range(n+1) for evens in compositions(n-a)]


def cycles(weight):
    for i in range(weight+1):
        for j in range(weight-i+1):
            for a in blocks(i):
                for b in blocks(j):
                    for c in blocks(weight-i-j):
                        seq=(a,b,c)
                        if min(seq,(b,c,a),(c,a,b))!=seq:
                            continue
                        if sum(len(parts) for _,parts in seq)%2:
                            yield seq


def offset(seq,h,d):
    gaps=[]
    for shift,even_parts in seq:
        gaps.append(h+2*shift)
        gaps.extend(2*x for x in even_parts)
    values=[]
    for start,length in enumerate(gaps):
        if length%2==0:
            continue
        val=0
        marked_bit=0
        for g in gaps[start:]+gaps[:start]:
            block=((1<<(g-1))-(1 if g%2 else 2))//3
            if marked_bit:
                block=(1<<g)-1-block
            val=(val<<g)+block
            marked_bit ^= int(g%2==0)
        values.append(val)
    return ((1<<d)-2)//6-min(values)-1


def coefficients(values,x):
    y,z,t=values[:3]
    diff=(z-y)/(3*x)
    second=(t-z)/(12*x)
    a=(second-diff)/(15*x)
    b=diff-5*x*a
    c=y-x*(a*x+b)
    assert a>0 and a*(64*x)**2+b*(64*x)+c==values[3]
    return [str(i) for i in (a,b,c)]


def rank_data(j,s):
    k=0
    weight=1+s//2
    while population(weight)<j:
        weight+=3
        k+=1
    base=2*k+2*weight+1
    shapes=list(cycles(weight))
    assert len(shapes)==population(weight)
    runs=[]
    for index in range(4):
        big=base+2*index
        rows=sorted((offset(shape,big-2*k,3*big+2+s),shape) for shape in shapes)
        assert len({value for value,_ in rows})==len(shapes)
        runs.append(rows[:j])
    assert all([shape for _,shape in rows]==[shape for _,shape in runs[0]] for rows in runs)
    polynomials=[coefficients([Fraction(rows[r][0]) for rows in runs],2**base) for r in range(j)]
    return dict(s=s,starting_H=base,weight=weight,cycles=len(shapes),
                coefficients_quadratic_linear_constant=polynomials)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rank',type=int,default=16)
    args=parser.parse_args()
    if args.rank<1:
        parser.error('rank must be a positive integer')
    print(json.dumps([rank_data(args.rank,s) for s in (0,2,4)],indent=2))
