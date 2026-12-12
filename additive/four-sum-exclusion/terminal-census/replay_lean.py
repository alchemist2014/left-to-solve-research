"""Check the source and table digests, then print Lean with the axiom queries."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys
base=Path(__file__).resolve().parent
receipt=json.loads((base/'Ranks.json').read_text(encoding='utf-8'))
for suffix,key in [('lean','source_sha256'),('txt','frozen_sha256')]:
    data=(base/('Ranks.'+suffix)).read_bytes()
    if sha256(data).hexdigest()!=receipt[key]:
        raise ValueError('Digest mismatch for Ranks.'+suffix)
text=(base/'Ranks.lean').read_text(encoding='utf-8')
rows=re.findall(r'\(\.node (\d+) (\d+)',text.split('def routes :')[0])
index={int(k):int(v) for k,v in rows}
if len(index)!=len(rows) or len(index)!=987:
    raise ValueError('Wrong number of distinct state keys')
expected={}
for line in (base/'states.txt').read_text(encoding='utf-8').splitlines()[2:]:
    idx,a,c,f,p,r,start,final=map(int,line.split()[:8])
    expected[a+16384*(c+4096*f)] = 7*p+r
if len(expected)!=44 or expected!={s:v for s,v in index.items() if v!=1}:
    raise ValueError('Potential or residue does not match the 44 published rows')
lines=(base/'states.txt').read_text(encoding='utf-8').splitlines()
if lines[0]!='reachable 987 arcs 1020 coaccessible 44 accepting 1 max 7':
    raise ValueError('Unexpected public table header')
r=[line.split() for line in lines[2:]]
keys=[a+16384*(c+4096*f) for _,a,c,f in (map(int,row[:4]) for row in r)]
published=[]
for j,row in enumerate(r):
    i,a,c,f,p,z,h,t=map(int,row[:8])
    if i!=j or h not in (0,1) or t not in (0,1):
        raise ValueError('Invalid public table row')
    edges=[]
    for arc in row[8:]:
        dest,w=map(int,arc.split(':'))
        if dest<0 or dest>=44 or w not in (0,1):
            raise ValueError('Invalid public table edge')
        edges.append(f'({keys[dest]},{w})')
    published.append(f'⟨{a},{c},{f},{p},{z},{str(bool(h)).lower()},{str(bool(t)).lower()},['+', '.join(edges)+']⟩')
if published!=re.findall(r'^  (⟨\d+,\d+,\d+,\d+,\d+,(?:false|true),(?:false|true),\[.*?\]⟩)',text,re.M):
    raise ValueError('Published table translation differs from checked rows')
inventory={'LastTriple.'+n for n in
   ['checked','startsChecked','audit_sound','local_check','propagate','all_walks','accepting_bound','no_terminal','updating','cost_split','tape_statistics','tape_bound','no_tape','tableChecked','census','ranksChecked','exact_reachable','viable_non_dead','exact_viable']}
if set(receipt['theorem_axioms'])!=inventory or receipt['errors'] or receipt['warnings']:
    raise ValueError('Incomplete axiom inventory or unsuccessful check')
for axioms in receipt['theorem_axioms'].values():
    if not set(axioms).issubset({'Classical.choice','propext','Quot.sound'}):
        raise ValueError('Unexpected axiom')
sys.stdout.write(text+'\n'+''.join('#print axioms '+n+'\n' for n in sorted(inventory)))
