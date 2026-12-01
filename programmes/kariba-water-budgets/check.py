"""Reproduce Kariba release-budget benchmarks using exact decimal fractions."""
import argparse
import calendar
import csv
import re
import subprocess
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from urllib.request import urlopen

BASE = 'https://www.zambezira.org/sites/default/files/'
REPORTS = {
    2022: ('ZAMBEZI%20RIVER%202022%20ANNUAL%20REPORT.pdf',
           'd5fc01d4e15862eaac7a1c8315757224668579ff52e448a26a3a625baf709bb6', 22500),
    2023: ('ZAMBEZI%20RIVER%20AUTHORITY%202023%20ANNUAL%20REPORT_24%20June%202024.pdf',
           '3fb51d8333df15cd8f5a707d978d55f0bdb89622e09a4b4a4a8883976c07bbdc', 15000),
    2024: ('ZAMBEZI%20RIVER%20AUTHORITY%202024%20ANNUAL%20REPORT_FINAL.pdf',
           'eb7e646eb0347c819b031f282beeab4ff7d102e6f8781fbe1fba3d6b0a441591', 8000),
    2025: ('Zambezi%20River%20Authority%202025%20Annual%20Report_Final.pdf',
           '6992aaaf7144800809f99743891dbe0471b219b9e4a083ee83071e169295f87f', 14000),
}
MONTHS = [calendar.month_abbr[i].upper() for i in range(1,13)]
FIELDS = ['year','month','north_plan','north_used','south_plan','south_used','cumulative_used']
CSV_FILE = Path(__file__).with_name('monthly.csv')


def extract(cache, year):
    file, digest, _ = REPORTS[year]
    path = cache/f'{year}.pdf'
    if not path.exists():
        data = urlopen(BASE+file, timeout=80).read()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'Source PDF differs from pinned version: {year}')
        path.write_bytes(data)
    assert sha256(path.read_bytes()).hexdigest() == digest
    text = subprocess.check_output(['pdftotext','-layout',str(path),'-'],text=True)
    rows = []
    for line in text.splitlines():
        fields = line.split()
        if len(fields) != 10 or fields[0] not in MONTHS:
            continue
        if not all(re.fullmatch(r'[0-9,]+(?:\.\d+)?%?',s) for s in fields[1:]):
            continue
        if not all('.' in fields[i] for i in (1,2,4,5,8)):
            continue
        values = [fields[i].replace(',','') for i in (1,2,4,5,8)]
        rows.append((str(year),fields[0],*values))
    assert [r[1] for r in rows] == MONTHS
    return rows


def required_cut(prior, remaining, budget):
    """Least allowed fractional reduction in any remaining month, or infeasible."""
    if prior > budget:
        return None
    if not remaining:
        return F(0)
    return max(F(0), F(prior+remaining-budget, remaining))


def checkpoint(flows, budgets, past):
    prior = [sum(bank[:past]) for bank in flows]
    remaining = [sum(bank[past:]) for bank in flows]
    cuts = [required_cut(p,r,b) for p,r,b in zip(prior,remaining,budgets)]
    pooled = required_cut(sum(prior),sum(remaining),sum(budgets))
    return (None if None in cuts else max(cuts)), pooled


def verify_small():
    # Directly list each feasible quarter-unit choice in the two remaining months;
    # integrality of the lower endpoints holds for the tested quarter cut grid
    # when values are interpreted in quarter units.
    count = 0
    for first,second in product(range(4),repeat=2):
        for prior,budget,numerator in product(range(3),range(7),range(5)):
            retained = F(4-numerator,4)
            choices = product(range(4*first+1),range(4*second+1))
            feasible = any(a >= 4*retained*first and b >= 4*retained*second
                           and 4*prior+a+b <= 4*budget for a,b in choices)
            cut = required_cut(prior, first+second, budget)
            assert feasible == (cut is not None and cut <= 1-retained)
            count += 1
    return count


def fmt(x):
    return 'infeasible' if x is None else f'{float(100*x):.2f}%'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-sources',type=Path,metavar='CACHE',help='compare with four original PDFs using pdftotext')
    args = parser.parse_args()
    with CSV_FILE.open() as f:
        rows = list(csv.reader(f))
    assert rows.pop(0) == FIELDS
    if args.check_sources:
        args.check_sources.mkdir(parents=True,exist_ok=True)
        original = [list(row) for y in REPORTS for row in extract(args.check_sources,y)]
        assert original == rows
    for year, (_,_,budget) in REPORTS.items():
        data = [r for r in rows if int(r[0])==year]
        assert [r[1] for r in data] == MONTHS
        flows = [[F(r[i]) for r in data] for i in (3,5)]
        for k,row in enumerate(data,1):
            gap = abs(sum(sum(bank[:k]) for bank in flows)-F(row[6]))
            assert gap <= F(2*k+1,200), 'published cumulative column exceeds rounding tolerance'
        print(year, 'sum of monthly bank use',*[float(sum(bank)) for bank in flows])
        for k in (0,6,9,10,11):
            print(' months elapsed', k, 'separate / pooled cuts:',
                  *(fmt(c) for c in checkpoint(flows,[budget,budget],k)))
        if year==2025:
            print(' 5% tolerance, after September:',
                  *(fmt(c) for c in checkpoint(flows,[F(105,100)*budget]*2,9)))
    print('quarter-grid feasibility decisions:',verify_small())
