"""Cross-check all archived polynomials by counting ordinary modular orbits."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import json

here=Path(__file__).resolve().parent
orbit_count=run_path(str(here/'automaton.py'))['orbit_count']


def masks_at_most(c):
    # Rank the binary choices in base four via a monotone digit-spread map.
    def value(j):
        return 2*int(format(j,'b'),4)
    hi=1
    while value(hi)<=c:
        hi*=2
    lo=0
    while hi-lo>1:
        mid=(hi+lo)//2
        if value(mid)<=c:
            lo=mid
        else:
            hi=mid
    return hi


def counts(d,c):
    b=(2**d-2)//6
    return orbit_count(2,d,[(0,b-c-1)])-1-masks_at_most(c)


cases=[]
data=json.loads((here/'ranked_polynomials.json').read_text())
for entry in data:
    h=entry['starting_H']
    d=3*h+2+entry['s']
    x=2**h
    for j,poly in enumerate(entry['coefficients_quadratic_linear_constant'],1):
        a,b,c=map(Fraction,poly)
        offset=a*x*x+b*x+c
        assert offset.denominator==1
        offset=int(offset)
        assert [counts(d,offset-1),counts(d,offset)]==[j-1,j]
    cases.append(dict(degree=d,checked_ranks=len(entry['coefficients_quadratic_linear_constant'])))
print(json.dumps(cases,indent=2))
