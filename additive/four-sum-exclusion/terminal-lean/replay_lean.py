"""Check the source and table digests, then print Lean with the axiom queries."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys
base=Path(__file__).resolve().parent
receipt=json.loads((base/'Tape.json').read_text(encoding='utf-8'))
for suffix,key in [('lean','source_sha256'),('txt','frozen_sha256')]:
    data=(base/('Tape.'+suffix)).read_bytes()
    if sha256(data).hexdigest()!=receipt[key]:
        raise ValueError('Digest mismatch for Tape.'+suffix)
text=(base/'Tape.lean').read_text(encoding='utf-8')
rows=re.findall(r'\(\.node (\d+) (\d+)',text)
index={int(k):int(v) for k,v in rows}
if len(index)!=len(rows) or len(index)!=987:
    raise ValueError('Wrong number of distinct state keys')
expected={}
for line in (base/'states.txt').read_text(encoding='utf-8').splitlines()[2:]:
    idx,a,c,f,p,r,start,final=map(int,line.split()[:8])
    expected[a+16384*(c+4096*f)] = 7*p+r
if len(expected)!=44 or expected!={s:v for s,v in index.items() if v!=1}:
    raise ValueError('Potential or residue does not match the 44 published rows')
inventory={'LastTriple.'+n for n in
   ['checked','startsChecked','audit_sound','local_check','propagate','all_walks','accepting_bound','no_terminal','updating','cost_split','tape_statistics','tape_bound','no_tape']}
if set(receipt['theorem_axioms'])!=inventory or receipt['errors'] or receipt['warnings']:
    raise ValueError('Incomplete axiom inventory or unsuccessful check')
for axioms in receipt['theorem_axioms'].values():
    if not set(axioms).issubset({'Classical.choice','propext','Quot.sound'}):
        raise ValueError('Unexpected axiom')
sys.stdout.write(text+'\n'+''.join('#print axioms '+n+'\n' for n in sorted(inventory)))
