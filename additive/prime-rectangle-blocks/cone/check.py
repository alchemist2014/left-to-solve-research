"""Rational controls and independent integer checks for two boundaries."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json


class Axis:
    def __init__(self,n,d,base,plateau):
        self.n,self.d,self.base,self.peak=n,d,base,plateau+1
        self.b=base**d
        self.slope=Q(n,d)
        self.den=sum(base**z for z in range(d))
        self.A=plateau

    def numerator(self,i,j,K):
        # Integrate the tilt by enumerating the little 1/d subintervals.
        return sum(self.base**z for z in range(self.d)
                   if i >= (self.n*j+z)//self.d-K)

    @lru_cache(None)
    def tail(self,i0,first,start):
        if start<=i0:
            return (Q(first)+Q(self.A,self.b-1))/self.b**i0
        return Q(self.A,(self.b-1)*self.b**(start-1))

    @lru_cache(None)
    def averaged(self,j,K,i0,first):
        # Algebraic formula for the two adjacent cutoffs.
        k,r=divmod(self.n*j,self.d)
        w=Q(self.base**(self.d-r)-1,self.b-1)
        return w*self.tail(i0,first,k-K)+(1-w)*self.tail(i0,first,k+1-K)

    @lru_cache(None)
    def oneside(self,other,K,i0,f,j0,g):
        # Sum one boundary with one geometric tail. A zero slope has
        # constant cutoff, hence the answer factors.
        if not self.n:
            return self.tail(i0,f,0)*other.tail(j0,g,0)
        stop=max(j0+1,((K+i0+1)*self.d+self.n-1)//self.n)
        ratio=other.b*self.base**self.n
        first=self.averaged(j0,K,i0,f)
        coef=first*g/other.b**j0
        for j in range(j0+1,stop):
            coef+=self.averaged(j,K,i0,f)*other.A/other.b**j
        end=self.averaged(stop,K,i0,f)
        assert end==self.averaged(stop+1,K,i0,f)*self.base**self.n
        coef+=end*other.A*ratio/((ratio-1)*other.b**stop)
        assert coef>=first*(Q(other.A,ratio-1)-1)/other.b**j0
        return coef


def coefficient(A,B,K,i,f,j,g):
    # The two excluded portions are disjoint because the slopes
    # multiply to less than one and the intercept K is nonnegative.
    return (A.oneside(B,K,i,f,j,g)+B.oneside(A,K,j,g,i,f)
            -A.tail(i,f,0)*B.tail(j,g,0))


def suitable(A,B,K):
    c=(Q(A.A,A.b-1)-1)*(Q(B.A,B.b*A.base**A.n-1)-1)/A.b
    assert c>0
    if B.n==0:
        return True
    power=((K//2-1)*B.d)//B.n
    constant=Q(A.A*B.A*A.b*B.b,(A.b-1)*(B.b-1))
    return constant/A.b**power < c/2


def direct(A,B,K,T):
    # Literal finite rectangle. Use common denominator to keep the
    # tabulation integral and two-dimensional suffix sums to evaluate
    # all arrival patterns by inclusion-exclusion.
    grid=[[0]*(T+1) for _ in range(T+1)]
    den=A.den*B.den*A.b**T*B.b**T
    for i in reversed(range(T)):
        for j in reversed(range(T)):
            u,v=A.numerator(i,j,K),B.numerator(j,i,K)
            assert u==A.den or v==B.den
            term=u*v*A.b**(T-i)*B.b**(T-j)
            grid[i][j]=term+grid[i+1][j]+grid[i][j+1]-grid[i+1][j+1]
    def value(i,f,j,g):
        return Q(f*g*grid[i][j]+(A.A-f)*g*grid[i+1][j]+
                 f*(B.A-g)*grid[i][j+1]+(A.A-f)*(B.A-g)*grid[i+1][j+1],den)
    omitted=(Q(A.A*B.A*A.b*B.b,(A.b-1)*(B.b-1))*
             (Q(1,A.b**T)+Q(1,B.b**T)))
    return value,omitted


def case(n,d,m,e,root,other):
    beta,gamma=root**d,other**e
    A=Axis(n,d,root,beta*other**m)
    B=Axis(m,e,other,gamma*root**n)
    assert A.slope*B.slope<1
    K=4
    while not (suitable(A,B,K) and suitable(B,A,K)):
        K+=2
    pairs=set(product(range(6),repeat=2))
    for j in (K,2*K,3*K,4*K):
        for t in range(-2,3):
            pairs.add((max(0,n*j//d-K+t),j))
            pairs.add((j,max(0,m*j//e-K+t)))
    T=12+max(i for i,j in pairs)+max(j for i,j in pairs)
    scale=max(beta**max(i,n*j//d-K)*gamma**max(j,m*i//e-K) for i,j in pairs)
    while min(beta,gamma)**T < 1000*scale*beta*gamma*A.A*B.A:
        T+=4
    brute,error=direct(A,B,K,T)
    counts=[0,0]
    for i,j in sorted(pairs):
        I=max(i,n*j//d-K)
        index=int(j-B.slope*I+K<K//2)
        for f,g in product((-1,0,A.A),(-1,0,B.A)):
            v=coefficient(A,B,K,i,f,j,g)
            w=brute(i,f,j,g)
            assert v>0 and abs(v-w)<=error and w>error,(n,d,m,e,K,T,i,j,f,g,v,w,error)
            counts[index]+=1
    return dict(lower_slope=str(A.slope),upper_slope=str(B.slope),
                beta=beta,gamma=gamma,peaks=[A.peak,B.peak],intercept=K,
                rectangle_side=T,grids=T*T,arrivals=len(pairs),
                lower_comparisons=counts[0],upper_comparisons=counts[1])


def controls():
    # Without the exponential tilt a cutoff changing by a whole step
    # can violate the prescribed fractional decay in the averaged tail.
    A=Axis(1,2,2,8)
    def uniform(j):
        return sum(A.tail(0,A.A,(j+u)//2) for u in range(2))/2
    assert uniform(2)*2<uniform(1)
    assert A.averaged(2,0,0,A.A)*2==A.averaged(1,0,0,A.A)
    # One boundary. gamma=2, vertical first arrival -1 at j=1 and
    # subsequent plateau 31/10. Two vertical steps reduce either
    # discounted horizontal tail by a factor of sixteen.
    def one_boundary(H):
        return -H(1)/2+Q(31,10)*(H(2)/4+H(3)/8)*Q(16,15)
    untilted=one_boundary(uniform)
    tilted=one_boundary(lambda j:A.averaged(j,0,0,A.A))
    assert untilted<0<tilted
    return dict(untilted_tail_ratio=str(uniform(2)/uniform(1)),
                tilted_tail_ratio="1/2",untilted_coefficient=str(untilted),
                tilted_coefficient=str(tilted))


def main():
    cases=[case(*data) for data in [
        (0,1,0,1,2,3),(2,1,0,1,2,3),(0,1,2,1,3,2),
        (1,2,1,2,2,2),(2,5,2,5,2,3),(1,3,3,2,2,3),
        (3,2,1,3,3,2),(2,3,4,3,2,2)]]
    print(json.dumps(dict(cases=cases,controls=controls(),
          totals={k:sum(row[k] for row in cases)
                  for k in ("grids","lower_comparisons","upper_comparisons")}),
          indent=2,sort_keys=True))


if __name__=="__main__":
    main()
