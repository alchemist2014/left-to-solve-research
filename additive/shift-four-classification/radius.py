"""Optimal radii in the four classified families, by all physical unit dilations."""
from math import gcd
import json

def scan(n):
    h = 2**(n-2)
    q = h+1
    modulus=4*q
    candidates=[2*q]*4
    winners=[1]*4
    # The one-odd family is a doubled shift-two system plus a free odd coin.
    # Its kernel parents have radius at least 2q. The other parents are
    # themselves doubled shift-one systems with a free odd coin.
    families = [[2*q], [4*2**j for j in range(n-2)], [2**j+int(j>=n-1) for j in range(n)], [2**j+int(j>=n-2) for j in range(n)]]
    for u in range(1,2*q,2):
        if gcd(u,q)!=1: continue
        for i in (1,2,3):
            residues=[u*a%modulus for a in families[i]]
            value=max(min(s,modulus-s) for s in residues)
            if value<candidates[i]:
                candidates[i]=value
                winners[i]=u
    return [n, modulus, candidates, winners]
if __name__=='__main__':
    print(json.dumps([scan(n) for n in range(4,18)],indent=2))
