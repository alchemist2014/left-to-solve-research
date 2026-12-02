"""Exact finite-word direct subset sums versus descendants of a carry partition."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product,combinations_with_replacement
from math import comb, factorial, gcd
import json

def occupancy(letters,t,h):
    q=len(letters)
    modulus=(1<<(q+h))+t
    mask=(1<<modulus)-1
    current=1
    coins=tuple((1<<i)*w for i,w in enumerate(letters))+tuple(1<<j for j in range(q,q+h))
    for x in coins:
        other=((current<<x)&mask)|(current>>(modulus-x))
        if current&other:
            return False
        current|=other
    return True

def transit(state,w):
    contents=[]
    for c in state:
        # Sum and difference children found by decoding *both* possible input bits.
        for bit in (0,1):
            output=(bit+c)&1
            d=(c+(bit-output)*w)//2
            if d<0: return None
            if d>0: contents.append(d)
    return tuple(sorted(contents))

@cache
def outgoing(state):
    t=sum(state)
    return tuple((w,target) for w in range(1,t+1,2) if (target:=transit(state,w)) is not None)

@cache
def graph_paths(state):
    edges=outgoing(state)
    stationary=[w for w,s in edges if s==state]
    assert len(stationary)<=1 and (not stationary or all(c==stationary[0] for c in state))
    ell=len(stationary)
    terms=Counter({(ell,0):1})
    for _,target in edges:
        if target==state: continue
        assert len(target)>len(state) and sum(state)==sum(target)
        for (loops,edges),value in graph_paths(target).items():
            terms[ell+loops,edges+1]+=value
    return terms

def polynomial_count(total,terms):
    return sum(v*(int(total==r) if not ell else comb(total-r+ell-1,ell-1))
               for (ell,r),v in terms.items() if r<=total)

def direct_words(t,counts):
    depths=(t.bit_length(),(2*t).bit_length())
    letters=tuple(range(1,t+1,2))
    bound=6 if t<=11 else 5
    terms=graph_paths((t,))
    for q in range(bound+1):
        good=0
        for word in product(letters,repeat=q):
            state=(t,)
            for w in word:
                state=transit(state,w)
                if state is None:break
            actual=occupancy(word,t,depths[0])
            assert actual==occupancy(word,t,depths[1])
            assert actual==(state is not None)
            good+=actual
            counts['full_modular_word_tests']+=len(depths)
        assert good==polynomial_count(q,terms)
        counts['exhaustive_polynomial_coefficients']+=1

def carry_to_end(letters,t,h):
    # Read subset sums in integer low block, with a single conditioned pair per residue.
    q=len(letters); Q=1<<q; lows=[0]
    for i,w in enumerate(letters):
        lows += [a+(1<<i)*w for a in lows]
    by_res={a%Q:a for a in lows}
    assert len(by_res)==Q
    z=[(t+a-by_res[(a+t)%Q])//Q for a in lows]
    return min(z)>=0

def legal_words(state,q,prefix=()):
    if not q:
        yield prefix
    else:
        for u,target in outgoing(state):
            yield from legal_words(target,q-1,prefix+(u,))

def quotient_signature(coins,N):
    # Mapping any available unit coin to signed 1 exhausts all normalized
    # representatives relevant to equivalence between two signed systems.
    options=[]
    for a in coins:
        if gcd(a,N)>1: continue
        inv=pow(a,-1,N)
        residues=((b*inv)%N for b in coins)
        options.append(tuple(sorted(min(x,N-x) for x in residues)))
    return min(options)

def prime_class_check(t,n,expected):
    h=t.bit_length()
    N=(1<<n)+t; q=n-h
    classes=set(); checked=0
    for word in legal_words((t,),q):
        A=[(1<<i)*u for i,u in enumerate(word)]+[1<<i for i in range(q,n)]
        classes.add(quotient_signature(A,N))
        checked+=1
    assert len(classes)==expected
    return checked

def main():
    counts=Counter()
    coeff={}
    for t in (3,5,7,9,11,13):
        direct_words(t,counts)
    for t in range(3,32,2):
        terms=graph_paths((t,))
        k=max(ell for ell,r in terms)-1
        c=Fraction(sum(v for (ell,r),v in terms.items() if ell==k+1),factorial(k))
        f=t;omega=0
        for a in range(2,t+1):
            while not f%a:
                f//=a; omega+=1
        assert k==omega
        coeff[str(t)]=str(c)
        table=Counter({(t,):1})
        for q in range(2*t+2):
            assert polynomial_count(q,terms)==sum(table.values())
            counts['finite_graph_length_checks']+=1
            following=Counter()
            for state,number in table.items():
                for w,s in outgoing(state):
                    following[s]+=number
            table=following
    for t in range(3,32,2):
        left=t
        expected=Fraction(1)
        for prime in range(3,t+1,2):
            exponent=0
            while left%prime==0:
                left//=prime
                exponent+=1
            if exponent: expected*=Fraction(coeff[str(prime)])**exponent/factorial(exponent)
        assert Fraction(coeff[str(t)])==expected
        counts['factored_coefficients']+=1
    for t in (3,5,7,11,13):
        counts['prime_normalized_orbit_tests']+=prime_class_check(t,2*t+2*t.bit_length()+1,int(coeff[str(t)]))
    for t in (3,5,7,9,15):
        for u,v in product((1,3,5,7,9,11),repeat=2):
            word=(u,)*4+(v,)*4+(1,)*4
            assert carry_to_end(word,t,5)==(t%u==0 and u%v==0)
            counts['divisor_converse_long_blocks']+=1
    print(json.dumps({'checks':dict(sorted(counts.items())),'leading_coefficients':coeff},indent=2))

if __name__=='__main__':
    main()
