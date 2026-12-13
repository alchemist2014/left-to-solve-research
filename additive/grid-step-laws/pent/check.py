"""Exact finite divisibility tests for reciprocal five-term polynomials."""
from pathlib import Path
import json
from math import gcd
from contextlib import redirect_stdout
import io
import runpy

def passes(poly,d):
    v=poly[-1][0]
    a=[0]*(v*(1+d*d)+1)
    for i,p in poly:
        for j,q in poly:
            a[i+j*d*d]+=p*q
    for i in range(len(a)-1,v*d-1,-1):
        c=a[i]
        if c:
            for j,p in poly:
                a[i+(j-v)*d]-=c*p
    return not any(a)

def check():
    counts={'tested':0,'two':0,'three':0,'both':0}
    matches=[]
    for v in range(2,21):
        for r in range(1,v):
            if gcd(v,r)!=1:
                continue
            for b in range(-5,6):
                for c in range(-5,6):
                    if not b*c or not 2+2*b+c:
                        continue
                    p=[(0,1),(v-r,b),(v,c),(v+r,b),(2*v,1)]
                    two,three=passes(p,2),passes(p,3)
                    counts['tested']+=1
                    counts['two']+=int(two)
                    counts['three']+=int(three)
                    if two and three:
                        counts['both']+=1
                        matches.append((v,r,b,c))
    assert matches==[(2,1,1,1)],matches
    output=io.StringIO()
    with redirect_stdout(output):
        m=runpy.run_path(str(Path(__file__).with_name('moments.py')))
    intervals=m['proof']
    assert len(intervals)==12
    print(json.dumps(dict(counts=counts,survivors_v_r_B_C=matches,negative_minor_depth_index_n=intervals),indent=2))
if __name__=="__main__":
    check()
