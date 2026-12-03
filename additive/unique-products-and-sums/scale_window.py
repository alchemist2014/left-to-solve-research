"""Bound the position of a singleton by exhaustive rational resonance checks."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json

# The first-band lemma gives these prefixes, with optional additional label 2s-1.
main=(0,1,2,3,5,7,12)
prefixes=[main[:n] for n in range(2,8)]+[(0,1,2,4),(0,1,2,3,6),(0,1,2,3,5,8)]


def formal_collision(labels):
    marks=[]
    for degree in range(1,15):
        for offset in range(-degree,1+degree*max(k for j,k in labels)):
            z=(degree,offset)
            count=sum(x[0]+y[0]==degree and x[1]+y[1]==offset
                      for x,y in combinations_with_replacement(marks,2))
            if count > (1 if z in labels else 2):
                return z
            if count==(0 if z in labels else 1):
                marks.append(z)
    raise AssertionError(labels)


def physical_collision(labels, limit):
    counts=[0]*(limit+1)
    marks=[]
    for w in range(1,limit+1):
        r=counts[w]
        if r > (1 if w in labels else 2):
            return w
        if r==(0 if w in labels else 1):
            marks.append(w)
            for x in marks:
                if w+x<=limit:
                    counts[w+x]+=1
    raise AssertionError((labels,limit))


def main_run():
    rows=[]
    # A sole first-band label forces six marks through 9a. Their three
    # positive pairs at 10a already violate the cap; no extra label above
    # 9a can erase an existing operand.
    isolated_marks=(1,2,3,5,7,9)
    assert sum(x+y==10 for x,y in combinations_with_replacement(isolated_marks,2))==3
    overall=Q(9)
    for t in prefixes:
        m=t[-1]
        for flag in (False,True):
            labels={(1,k) for k in t}
            if flag:labels.add((2,-1))
            d,k=formal_collision(labels)
            generic=Q(d)+Q(max(0,k),m)
            slopes={Q(n,b) for b in range(1,4*d+1) for n in range(b*m+1,2*d*(m+1)+1)}
            maxratio=Q(0)
            arg=None
            for s in sorted(slopes):
                p,q=s.numerator,s.denominator
                physical={j*p+o*q for j,o in labels}
                F=physical_collision(physical,100*p)
                if Q(F,p)>maxratio:
                    maxratio=Q(F,p)
                    arg=str(s)
            overall=max(overall,generic,maxratio)
            rows.append(dict(t=t,flag=flag,generic=[d,k],generic_ratio=str(generic),
                             rational_tests=len(slopes),max_ratio=str(maxratio),max_scale=arg))
    print(json.dumps(dict(rows=rows,total_rational_tests=sum(r['rational_tests'] for r in rows),
                          single_low_label_operand_bound=max(isolated_marks),
                          maximum_ratio=str(overall)),indent=2))


if __name__=='__main__':main_run()
