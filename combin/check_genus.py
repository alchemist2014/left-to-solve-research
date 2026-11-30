"""Recover genus-three counts from independently enumerated reduced partitions."""
from fractions import Fraction
from math import comb, factorial,prod
from pathlib import Path

r={int(n):(int(t),int(g)) for n,t,g in
   (line.split() for line in Path('genus-extended-values.txt').read_text().splitlines())}
for n,(total,reduced_g3) in r.items():
    count=sum(comb(2*n,n-m)*r[m][1] for m in r if m<=n)
    if n<8:
        assert count==0
        continue
    a=35*n**6-819*n**5+7589*n**4-36009*n**3+93464*n**2-129060*n+95040
    conjecture=Fraction(a*factorial(2*n),2**13*3**4*5*7*prod(2*n-j for j in range(1,12,2))*factorial(n-8)*factorial(n))
    assert count==conjecture,(n,count,conjecture)
    print(n,total,reduced_g3,count,'OK')
