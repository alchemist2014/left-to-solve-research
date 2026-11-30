"""Determine finite Hensel covering certificates for the 49 coefficient quadruples."""
from pathlib import Path
from itertools import product
import re

def coeffs():
    s=(Path(__file__).parent/'sources/A272979.seq').read_text()
    line=next(x for x in s.splitlines() if '49 quadruples' in x)
    return [tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',line)]

def good_classes(t,p,M,maxv):
    # For each coordinate, classify residues by valuation of that partial derivative.
    tables=[]
    for c,d in zip(t,(2,2,3,4)):
        allvals=set(); goodvals=set()
        for x in range(M):
            value=c*x**d%M
            allvals.add(value)
            if c*d*x**(d-1)%p**(maxv+1):
                goodvals.add(value)
        tables.append((allvals,goodvals))
    # Coefficients carry one bit precisely when some coordinate's derivative suffices.
    allr={0};good=set()
    for av,gv in tables:
        good={ (x+y)%M for x in good for y in av }|{ (x+y)%M for x in allr for y in gv }
        allr={ (x+y)%M for x in allr for y in av }
    return good
def main():
    for p in (2,3,5,7,11,13):
        holes={}
        valuations={}
        for t in coeffs():
            for v in range(3):
                m=p**(2*v+1)
                good=good_classes(t,p,m,v)
                if len(good)==m:break
                if p!=2:break
            valuations[v]=valuations.get(v,0)+1
            if len(good)<m:holes[t]=sorted(set(range(m))-good)
        print('prime',p,'maximum valuation certificate histogram',valuations,'exceptions',holes)
        assert not holes
if __name__=='__main__':main()
