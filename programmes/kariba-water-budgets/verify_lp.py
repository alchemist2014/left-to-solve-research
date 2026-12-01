"""Independent LP for the monthly cuts, using SciPy/HiGHS."""
import csv

import numpy as np
from scipy.optimize import linprog
from check import CSV_FILE, REPORTS, checkpoint
from fractions import Fraction as F


def solve(demand, elapsed, limit, pooled):
    # One decision per bank and calendar month, plus maximum fractional cut.
    n = len(demand)
    bounds = [(x,x) if i%12 < elapsed else (0,x) for i,x in enumerate(demand)] + [(0,1)]
    rows, rhs = [], []
    for i, d in enumerate(demand):
        if i%12 >= elapsed:
            row = np.zeros(n+1)
            row[i],row[-1] = -1,-d
            rows.append(row)
            rhs.append(-d)
    groups = [range(n)] if pooled else [range(12),range(12,24)]
    for group in groups:
        row = np.zeros(n+1); row[list(group)] = 1
        rows.append(row); rhs.append(2*limit if pooled else limit)
    objective = np.zeros(n+1); objective[-1] = 1
    r = linprog(objective,A_ub=rows,b_ub=rhs,bounds=bounds,method='highs')
    assert r.status in (0,2),r.message
    return r.fun if r.success else None


if __name__ == '__main__':
    with CSV_FILE.open() as file:
        rows = list(csv.DictReader(file))
    count = 0
    for year, (_,_,budget) in REPORTS.items():
        data = [r for r in rows if int(r['year'])==year]
        flows = [[F(r[key]) for r in data] for key in ('north_used','south_used')]
        demand = [float(x) for bank in flows for x in bank]
        for scale in [F(1),F(105,100)]:
            limit = scale*budget
            for m in range(13):
                predictions = checkpoint(flows,[limit,limit],m)
                for pooled, expected in enumerate(predictions):
                    lp = solve(demand,m,float(limit),pooled)
                    assert (lp is None)==(expected is None)
                    if lp is not None: assert abs(lp-float(expected))<1e-8
                    count += 1
    print(f'{count} independent monthly LP decisions matched')
