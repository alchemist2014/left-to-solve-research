"""Prove no positive law for (1,2,3,6) giving an interval plus a 5-digit uniform."""
from fractions import Fraction as F
from math import comb, lcm
from collections import Counter
M=10

def scaled_add(P,Q,c):
    assert len(P)==len(Q)
    for i,x in enumerate(Q): P[i]+=c*x

def product(P,Q):
    a=[0]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q):
            a[i+j]+=x*y
    return a

def deconvolve(m_out,C):
    # m_n has coefficient k multiplying a^(2n-2k)b^(2k)
    m_in=[[F(1)]]
    for n in range(1,M+1):
        p=m_out[n].copy()
        for k in range(1,n):
            scaled_add(p,product(m_in[k],m_in[n-k]), -comb(2*n,2*k)*C**(2*k))
        m_in.append([x/(1+C**(2*n)) for x in p])
    return m_in

def moments():
    # Centered 2 times the output = uniform on [-a,a] plus b times {-4,-2,0,2,4}
    digits=[F(1)]+[F(2*(4**k+16**k),5) for k in range(1,M+1)]
    mout=[[comb(2*n,2*k)*digits[k]/(2*n-2*k+1) for k in range(n+1)] for n in range(M+1)]
    f=deconvolve(deconvolve(mout,3),2)
    scale=lcm(*(x.denominator for row in f for x in row))
    return [[int(scale*x) for x in row] for row in f]

def minor(f,n):
    # Gram of X^j, X^(j+2), ..., X^n. X twice the centered input.
    j=n%2
    s=n//2+1
    dp={0:[1]}
    for row in range(s):
        step={}
        for mask,p in dp.items():
            for col in range(s):
                bit=1<<col
                if mask&bit:continue
                term=product(p,f[j+row+col])
                sign=(-1)**((mask>>(col+1)).bit_count())
                scaled_add(step.setdefault(mask|bit,[0]*len(term)),term,sign)
        dp=step
    det=dp[(1<<s)-1]
    d=s*(s-1+j)
    assert len(det)==d+1
    # x=b²/(a²+b²). det divided by (a²+b²)^d has Bernstein coefficients below.
    return [F(c,comb(d,k)) for k,c in enumerate(det)]

def bisect(row):
    left=[];right=[]
    while row:
        left.append(row[0])
        right.append(row[-1])
        row=[(a+b)/2 for a,b in zip(row,row[1:])]
    return left,right[::-1]

def prove(table,depth=0,index=0):
    for n,coeff in enumerate(table,2):
        if max(coeff)<0:
            return [(depth,index,n)]
    if depth>=25:raise AssertionError((depth,index))
    left,right=zip(*(bisect(row) for row in table))
    return prove(left,depth+1,index*2)+prove(right,depth+1,index*2+1)

f=moments()
proof=prove([minor(f,n) for n in range(2,M+1)])
print('negative determinant intervals',len(proof),'max dyadic depth',max(x for x,y,z in proof))
print('degree counts',Counter(z for x,y,z in proof))
print(proof)
