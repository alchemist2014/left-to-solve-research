"""Exhaust every forbidden set at each listed small group, including the empty set."""
import json
from itertools import groupby
from pathlib import Path
from runpy import run_path

api = run_path(str(Path(__file__).with_name("automaton.py")))
dimension, orbit_count = api["dimension"], api["orbit_count"]

def verify(q,m):
    n=q**m+1
    result=[]
    for i in range(n):
        a=i
        orbit={i}
        while (a:=q*a%n) not in orbit:orbit.add(a)
        value=sum(1<<x for x in orbit)
        if value not in result:result.append(value)
    for blocked in range(1<<n):
        intervals=[]
        for on,grp in groupby(range(n),key=lambda i:bool(blocked & (1<<i))):
            part=list(grp)
            if on: intervals.append((part[0],part[-1]))
        survivors=[s for s in result if not s&blocked]
        assert sum(s.bit_count() for s in survivors)==dimension(q,m,intervals)
        assert len(survivors)==orbit_count(q,m,intervals)
    return dict(base=q,degree=m,modulus=n,all_forbidden_sets=1<<n)
if __name__=='__main__':
    print(json.dumps([verify(q,m) for q,m in [(2,1),(2,2),(2,3),(3,1),(3,2),(4,1),(5,1),(7,1),(11,1)]],indent=2))
