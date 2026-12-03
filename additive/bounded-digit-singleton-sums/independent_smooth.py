"""Finite stress tests of integer-pair transfer for positive {2,3}-units."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from functools import cache
import json


def smooth(N):
    values=[]
    a=1
    while a<=N:
        b=a
        while b<=N:
            values.append(b);b*=3
        a*=2
    return sorted(values)


@cache
def expressions(bound,d):
    U=smooth(bound)
    by=defaultdict(list)
    by[0]=[()]
    for k in range(1,d+1):
        for parts in combinations_with_replacement(U,k):
            v=sum(parts)
            if v<=bound: by[v].append(parts)
    return by


def ablate(terms,d):
    # terms = list of positive target values by center, possibly nonintegral.
    target=sum(terms)
    if target.denominator!=1:
        return {'integral_target':False,'physical':0}
    N=int(target); known=expressions(N,d)
    bins=range(len(terms))
    counts=Counter()
    for a,forms in known.items():
        if a>N//2 or N-a not in known: continue
        b=N-a
        counts['physical']+=1
        patterns=set()
        tokens_count=0
        for ia,A in enumerate(forms):
            for ib,B in enumerate(known[b]):
                if a==b and ia>ib: continue
                tokens_count+=1
                local=False
                for placement in product(bins,repeat=len(A)+len(B)):
                    x=[0]*len(terms);y=[0]*len(terms)
                    for u,j in zip(A,placement):x[j]+=u
                    for u,j in zip(B,placement[len(A):]):y[j]+=u
                    if tuple(xi+yi for xi,yi in zip(x,y))!=terms:continue
                    patterns.add(tuple(sorted([tuple(x),tuple(y)])))
                    local=True
                counts['labeled_token_expansions']+=1
                counts['fully_local_expansions' if local else 'mixed_expansions']+=1
        counts['physical_with_multiple_tokenizations']+=tokens_count>1
        if not patterns: counts['physical_without_local_assignment']+=1
        if len(patterns)>1:counts['physical_with_distinct_origin_vectors']+=1
    return {'integral_target':True,'integral_coordinates':all(t.denominator==1 for t in terms),
            **dict(counts)}


def test():
    cases=[]
    for x,y,d in [(2,3,2),(8,5,2),(11,7,2),(19,12,2),(27,17,2),(46,29,1),(84,53,1)]:
        P,Q=2**x,3**y
        for alpha,beta,low in [(Fraction(1),Fraction(1),0),(Fraction(1,2),Fraction(1,3),1)]:
            terms=(alpha*P,beta*Q)+((Fraction(low),) if low else ())
            r=ablate(terms,d)
            cases.append({'two_exp':x,'three_exp':y,'d':d,'center_ratio':str(Fraction(P,Q)),
                          'coefficients':list(map(str,(alpha,beta))),'low':low,**r})
            assert r.get('physical',0)>0 or low
        den=5
        # Rational center values whose fractional parts exactly cancel, for
        # an integral total although neither target term is an integer.
        num=next(k for k in range(1,den) if (P+k*Q)%den==0)
        for k in (num, num+1):
            terms=(Fraction(P,den),Fraction(k*Q,den))
            r=ablate(terms,d)
            cases.append({'two_exp':x,'three_exp':y,'d':d,'center_ratio':str(Fraction(P,Q)),
                          'coefficients':['1/5',str(Fraction(k,den))],'low':0,**r})
            if k==num:
                assert r['integral_target'] and not r['integral_coordinates']
                assert r.get('fully_local_expansions',0)==0
            else:
                assert not r['integral_target']
        expressions.cache_clear()
    return cases


if __name__=='__main__':
    cases=test()
    print(json.dumps({'fields':'Expansions are unordered tokens, assigned to the two integer operands.',
        'cases':cases,'totals':{key:sum(c.get(key,0) for c in cases)
            for key in ('physical','labeled_token_expansions','fully_local_expansions','mixed_expansions',
                'physical_without_local_assignment','physical_with_multiple_tokenizations',
                'physical_with_distinct_origin_vectors')}},indent=2))
