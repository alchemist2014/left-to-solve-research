from itertools import product
from math import gcd
def covering(abc,p,depth):
    m=p**depth
    tab=[]
    for coeff in abc:
        vals=set()
        good=set()
        for x in range(m):
            vals.add(coeff*x*x%m)
            if (2*coeff*x) % p**((depth-1)//2+1):
                good.add(coeff*x*x%m)
        tab.append((vals,good))
    allv={0};g=set()
    for a,b in tab:
        g={(x+y)%m for x in g for y in a}|{(x+y)%m for x in allv for y in b}
        allv={(x+y)%m for x in allv for y in a}
    g.discard(0)
    fourth={pow(x,4,m) for x in range(m)}
    cover={(s+w)%m for s in g for w in fourth}
    return set(range(m))-cover
for abc in ((1,2,11),(1,2,12),(1,2,13),(2,3,5)):
    print('triple',abc)
    for p in (2,3,5,11,13):
        if 2*abc[0]*abc[1]*abc[2]%p:continue
        for depth in ([3,5,7] if p==2 else [1,2,3]):
            holes=covering(abc,p,depth)
            print('p^k',p,depth,'holes',len(holes),sorted(holes)[:24])
            if not holes:break
        assert not holes, (abc,p,holes)
