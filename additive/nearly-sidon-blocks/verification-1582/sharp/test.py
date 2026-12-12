"""Enumerate sums and differences of truncated modular progressions."""
from collections import Counter
import json
from math import gcd

def run(p,g,D,j,standard,stats):
    L=p*p
    allbits=(1<<L)-1
    A,B=D+(j+g)*p,D+j*p
    d=D*pow(g,-1,p)%p
    if d*2>p:
        A,B=B,A
        d=p-d
        stats['swaps']+=1
    assert 1<=d<=p//2
    if standard:
        assert D==g*d and A-B==g*p
    stats['pairs']+=1
    if any(p%a==0 for a in range(2,p)):
        stats['composite_p_pairs']+=1
    def shift(bits,z):
        r=z%L
        return ((bits<<r)&allbits)|(bits>>(L-r))
    def points(C,k):
        return [C*r % L for r in range(k)]
    def mask(xs):
        m=0
        for x in xs:
            m|=1<<x
        return m

    # x and y enumerate integer coordinates directly, without using any inverse
    # in the coverage calculation. The inverse above chooses the range to test.
    rect=standard and p<=20
    X=points(A,2*p-d if rect else p+d)
    Y=points(B,p+d)
    Z=points(-B,p+d)
    def verify(u,v,plus,minus):
        assert 0<=u<=p-d and 0<=v<=d
        missing=allbits^plus
        absent=allbits^minus
        assert missing.bit_count()==absent.bit_count()==(p-d-u)*(d-v)
        expected=mask((A*b-B*r)%L for b in range(d+u,p) for r in range(1,d-v+1))
        assert missing==expected
        assert absent==shift(expected,-B*(p+v-1))
        if p<=9 and standard:
            for sign,got in [(1,plus),(-1,minus)]:
                assert got==mask((A*x+sign*B*y)%L for x in range(p+u) for y in range(p+v))
                stats['literal_cross_checks']+=1
        stats['signed_width_pairs']+=2
        stats['residue_targets']+=2*L
        stats['missing_residues']+=missing.bit_count()+absent.bit_count()
        if u==v==d-1:
            z=(B*(p-2)+(A-B)*(p-1))%L
            assert (missing>>z)&1
            stats['explicit_misses']+=1
        if u==v==d:
            assert plus==minus==allbits
            stats['signed_covers_at_threshold']+=2

    if rect:
        # Test the entire rectangle including every equal width in the claim.
        for v in range(d+1):
            y,z=mask(Y[:p+v]),mask(Z[:p+v])
            plus=minus=0
            for k,x in enumerate(X,1):
                plus|=shift(y,x)
                minus|=shift(z,x)
                if k>=p:
                    verify(k-p,v,plus,minus)
        stats['complete_rectangular_grids']+=1
    else:
        # Grow squares by appending one row and one column.
        x,y,z=mask(X[:p]),mask(Y[:p]),mask(Z[:p])
        plus=minus=0
        for i in X[:p]:
            plus|=shift(y,i)
            minus|=shift(z,i)
        verify(0,0,plus,minus)
        for k in range(p,p+d):
            x|=1<<X[k]
            plus|=shift(y,X[k])|shift(x,Y[k])
            minus|=shift(z,X[k])|shift(x,Z[k])
            y|=1<<Y[k]
            z|=1<<Z[k]
            verify(k+1-p,k+1-p,plus,minus)

if __name__=='__main__':
    original,extra=Counter(),Counter()
    for p in range(2,66):
        for g in range(1,7):
            for j in [0,1]:
                for d in range(1,p//2+1):
                    if gcd(p,g*d)==1:
                        run(p,g,g*d,j,True,original)
                for D in range(1,p):
                    if gcd(p,g*D)==1 and (D%g or 2*D>p*g):
                        run(p,g,D,j,False,extra)
    print(json.dumps(dict(original=original,additional=extra),sort_keys=True,indent=2))
