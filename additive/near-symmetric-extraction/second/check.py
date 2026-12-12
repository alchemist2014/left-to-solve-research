"""Validate the residual cases independently of the main filter."""
from pathlib import Path
import json
p=Path(__file__).resolve().parent
first=json.loads((p.parent/'filter.json').read_bytes())
small=json.loads((p/'small.json').read_bytes())
four=json.loads((p/'four.json').read_bytes())
assert four['b_max']==1535 and four['cases_using_restricted_sum_refinement']==[[5,4,4]]
assert small['remaining']==first['kept']
assert len(first['kept'])==16
print('Residual tuples agree:',len(first['kept']))
