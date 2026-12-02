from threshold_count import leader_count
from pathlib import Path
import json
cases=json.loads(Path('threshold_input.json').read_text())
checks=0
for rec in cases:
    q,m=rec['q'],rec['m']
    for rank,a in enumerate(rec['leaders'],1):
        assert leader_count(q,m,a)==rank and leader_count(q,m,a+1)==rank-1,(q,m,rank)
        checks+=2
print(json.dumps(dict(cases=len(cases),exact_threshold_counts=checks,maximum_degree=max(r['m'] for r in cases))))
