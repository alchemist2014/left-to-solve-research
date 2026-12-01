"""Reprice contract 67-0295-229 over every corner of two quantity intervals."""
from decimal import Decimal as D, ROUND_HALF_UP
from itertools import product
from pathlib import Path
import csv

with Path(__file__).with_name('iowa-67-0295-229.csv').open() as f:
    rows = {row['line']: row for row in csv.DictReader(f)}
assert len(rows)==20
for row in rows.values():
    for j in range(1,4):
        extension = D(row['quantity']) * D(row[f'price{j}'])
        assert extension.quantize(D('.01'),rounding=ROUND_HALF_UP)==D(row[f'amount{j}'])
base = [sum(D(row[f'amount{j}']) for row in rows.values()) for j in range(1,4)]
assert base == list(map(D,['1189650.55','1288492.39','1440461.31']))
groups = [('0030','0040'),('0050','0060')]
gaps = []
for selection in product((0,1), repeat=2):
    costs = base.copy()
    for group,which in zip(groups,selection):
        for j in range(1,4):
            for line in group:
                costs[j-1] += D(rows[line]['quantity'])*(D(rows[group[which]][f'price{j}'])-D(rows[line][f'price{j}']))
    gaps.append((costs[1]-costs[0],costs[2]-costs[0]))
print('Published bids:', base)
print('Minimum premium over low bid under separate mix and binder totals:', [min(v) for v in zip(*gaps)])
