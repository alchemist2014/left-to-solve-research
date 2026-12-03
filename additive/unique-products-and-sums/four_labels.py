"""Force all cap-two representations with singleton support 0,d,e,f."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def run(seeds,limit):
    marks=[0]
    counts={}
    # counts include positive-positive pairs only. Once all pending sums are
    # accounted for, an empty tail follows by induction.
    for x in range(1,limit+1):
        before=counts.get(x,0)
        need=1 if x in seeds else 2 if before else 0
        if not before<=need<=before+1:
            return 'inconsistent',x
        if before<need:
            for a in marks[1:]:
                counts[x+a]=counts.get(x+a,0)+1
            counts[2*x]=counts.get(2*x,0)+1
            marks.append(x)
        if x>=max(seeds) and x>=2*marks[-1]:
            return 'finite',tuple(marks)
    return 'unresolved',limit


def primitive(d,e,f):
    h=gcd(d,gcd(e,f))
    return (d//h,e//h,f//h)


def candidates():
    rational=set()
    for a in range(2,11):
        for b in range(1,a):
            if gcd(a,b)>1:continue
            state,first=run({a,b},200)
            if state=='finite':
                assert (a,b,first)==(2,1,(0,1))
                first=4
            else: assert state=='inconsistent'
            for n in range(1,11):
                for i in range(n*first//b+1):
                    for j in range((n*first-i*b)//a+1):
                        z=i*b+j*a
                        if a*n<z:rational.add(primitive(n*b,n*a,z))
    coupled=set()
    for n in range(2,11):
        for l in range(1,n):
            for j in range(n-l):
                # n=j*e+l*f with f>e>1 and s*e=i+k*f
                for s in range(1,11):
                    for k in range(s):
                        for i in range(s*n//(j+l)+1):
                            den=l*s+k*j
                            num=i*l+k*n
                            last=n*den-j*num
                            if den<num and l*num<last:
                                coupled.add(primitive(l*den,l*num,last))
    return rational,coupled


def main():
    a,b=candidates()
    tally=Counter()
    finite=set()
    latest=0
    max_seed=0
    for seeds in sorted(a|b):
        status,result=run(set(seeds),max(2000,4*seeds[-1]+100))
        tally[status]+=1
        max_seed=max(max_seed,seeds[-1])
        if status=='finite':finite.add(result)
        if status=='inconsistent':latest=max(latest,result)
        if status=='unresolved':print('unresolved',seeds,result);raise ValueError
    return dict(rational_branch=len(a),coupled_branch=len(b),total=len(a|b),
                maximum_scaled_seed=max_seed,last_contradiction=latest,outcomes=dict(tally),
                terminal_mark_sets=sorted(finite))
if __name__=='__main__':print(json.dumps(main(),indent=2))
