"""Rebuild the aggregate results from the two original HDX inventory files."""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import log2, prod
from pathlib import Path
from urllib.request import urlopen

SOURCES = {
    'liberia-water-point-data.csv': (
        'https://data.humdata.org/dataset/fe09a42b-b193-422c-bc19-8b6b6c1b889c/resource/3493a876-ff15-4b64-aaad-d39926e7431b/download/liberia-flow-data.csv',
        '3fa9af98efddde73fc9e967364599f5c938beb80c3b7d79723c5f6d5f4fe4a08'),
    'water-point-locations-based-on-2012-survey.csv': (
        'https://data.humdata.org/dataset/a286ee10-c3df-42ec-9410-1c0cb57bd9c1/resource/07cd35e9-8481-4ae9-b439-d3077e04e6a9/download/sierra-leone-water-points-2012.csv',
        'c9a1e58777ce3577e498c014d01b2b78e10f367055356eaad953cb07ef283b64')
}


def source(directory, name):
    path = directory / name
    url, digest = SOURCES[name]
    if not path.exists():
        with urlopen(url, timeout=90) as response:
            data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError('Remote source changed: '+name)
        path.write_bytes(data)
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError('Cached source changed: '+name)
    return path


def classify(values):
    return next(iter(values)) if len(values) == 1 else 'mixed'


def power(counts):
    return prod(x**x for x in counts)


def information(yy, yn, ny, nn):
    cells = (yy, yn, ny, nn)
    n = sum(cells)
    rows, cols = (yy+yn, ny+nn), (yy+ny, yn+nn)
    # Ratios encode 2^(n times the requested bits), so comparisons are exact.
    mutual = Fraction(n**n * power(cells), power(rows)*power(cols))
    conditioned = Fraction(power((yy+nn, yn+ny)), power(cells))
    return mutual, conditioned


def liberia(path):
    groups = {year: defaultdict(set) for year in ('2011', '2017')}
    with path.open(encoding='utf-8-sig', newline='') as f:
        assert next(f).strip() == 'sep=,'
        reader = csv.DictReader(line for line in f if line.strip())
        for row in reader:
            year = row['report_date'][:4]
            if year in groups and row['source'] == 'WASH Liberia':
                assert row['wpdx_id'] and row['status_id'] in ('yes','no','unknown')
                groups[year][row['wpdx_id']].add(row['status_id'])
    first, last = ({k: classify(v) for k,v in groups[y].items()} for y in groups)
    print('Liberia unique-ID status counts:', Counter(first.values()), Counter(last.values()))
    transitions = Counter((first[i], last[i]) for i in first.keys() & last.keys())
    print('Linked status transitions:', sorted(transitions.items()))
    yes_yes, yes_no = transitions['yes','yes'], transitions['yes','no']
    no_yes, no_no = transitions['no','yes'], transitions['no','no']
    uy, un = (sum(transitions[s,r] for r in ('unknown','mixed')) for s in ('yes','no'))
    n = sum(transitions.values())
    bounds = [(yes_yes+i, yes_no+uy-i, no_yes+j, no_no+un-j)
              for i,j in product(range(uy+1), range(un+1))]
    deficit = [yn-ny for _,yn,ny,_ in bounds]
    values = list(zip(*(information(*t) for t in bounds)))
    def bits(x):
        return (log2(x.numerator)-log2(x.denominator))/n
    print(f'{n} linked IDs, {len(bounds)} completions of the count table; loss {min(deficit)} to {max(deficit)}')
    for name, v in zip(('mutual information','agreement-conditioned information'),values):
        print(f'{name}: {bits(min(v)):.8f} to {bits(max(v)):.8f} bits')
    assert (n, uy, un, min(deficit), max(deficit)) == (817,22,5,40,67)


def sierra_leone(path):
    # Each district retains (completed records, fully functional, both full and
    # year-round, partly damaged but functioning, both partial and year-round).
    groups = defaultdict(lambda:[0]*5)
    with path.open(encoding='latin-1', newline='') as f:
        for row in csv.DictReader(f):
            status = row['funct']
            if status == 'No- still under construction':
                continue
            assert status in ('Yes- functional','Yes- but partly damaged','No- broken down')
            full, partial = status == 'Yes- functional', status == 'Yes- but partly damaged'
            year_round = row['season'] == 'Water year-round'
            a = groups[row['DISTRICT']]
            for i,flag in enumerate((True,full,full and year_round,partial,partial and year_round)):
                a[i] += int(flag)
    for partial in (False, True):
        scores = {k:(Fraction(f+p*partial,n), Fraction(y+py*partial,n))
                  for k,(n,f,y,p,py) in groups.items()}
        inversions = 0
        for a,b in combinations(scores,2):
            x,y = (scores[a][i]-scores[b][i] for i in range(2))
            inversions += x*y < 0
        left = max(scores,key=lambda k:scores[k][0])
        right = max(scores,key=lambda k:scores[k][1])
        x,y = (scores[left][i]-scores[right][i] for i in range(2))
        switch = x/(x-y)
        for w,leader in [(0,left),(switch,left),(1,right)]:
            def value(k):
                a,b=scores[k]
                return (1-w)*a+w*b
            assert all(value(k)<=value(leader) for k in scores)
            assert {k for k in scores if value(k)==value(leader)} == (
                {left,right} if w==switch else {leader})
        print(f'Include partially functional = {partial}: {inversions} reversed pairs; '
              f'{left} -> {right} at {switch}')
    return groups


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache',type=Path,help='directory for the two unmodified source CSVs')
    parser.add_argument('--districts',type=Path,help='optional output CSV of 14 aggregate rows')
    args=parser.parse_args()
    args.cache.mkdir(exist_ok=True,parents=True)
    liberia(source(args.cache,'liberia-water-point-data.csv'))
    groups=sierra_leone(source(args.cache,'water-point-locations-based-on-2012-survey.csv'))
    if args.districts:
        with args.districts.open('w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(('district','completed','fully_functional','full_and_year_round',
                             'partly_damaged_functioning','partial_and_year_round'))
            writer.writerows((d,*groups[d]) for d in sorted(groups))
