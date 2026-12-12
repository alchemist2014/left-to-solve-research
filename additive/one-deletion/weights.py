"""Two checks of the weighted gap law for the odd construction."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json

D = (-2,2,5)
G = (9,12,13,15,17)
P = dict(zip(G,(Fraction(i,300) for i in (60,57,62,68,53))))
K = Counter(a-b for a,b in product(D,repeat=2))
U = Counter({0:1})
H = Counter()
assert sum(P.values()) == 1
mu = sum(g*P[g] for g in G)
assert mu == Fraction(1317,100)
end = max(G)+max(K)
for i in range(1,end+max(K)+1):
    U[i]=sum(P[g]*U[i-g] for g in G)
for d in range(1,end+1):
    H[d] = sum(P[g]*(K[d-g]+H[d-g]) for g in G)
    assert H[d] == sum(K[e]*U[d-e] for e in K if d-e>0)
assert max(H.values()) == Fraction(299,300)
assert all(H[d]==0 for d in K if d>0)
print(json.dumps(dict(gaps=G,mean=str(mu),H=[str(H[d]) for d in range(1,end+1)],
                      max_at=[d for d in H if H[d]==max(H.values())]),indent=2))
