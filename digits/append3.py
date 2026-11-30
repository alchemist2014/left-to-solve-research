"""Find and certify an explicit progression avoiding each prescribed initial length."""
from math import gcd,lcm
for h in range(1,65):
    m=lcm(*(int('1'+'3'*i) for i in range(1,h+1)))
    assert all(gcd(1,m)==1 and m%int('1'+'3'*i)==0 for i in range(1,h+1))
    for j in range(1,4):
        p=1+j*m
        for i in range(1,h+1):
            q=int(str(p)+'3'*i)
            divisor=int('1'+'3'*i)
            assert 1<divisor<q and q%divisor==0
    if h in (1,4,8,16,32,64):print(h,len(str(m)))
