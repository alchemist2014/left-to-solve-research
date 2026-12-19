"""Run the 14- or 15-mark search in resumable first-two-gap rectangles.

Use the serial build of wide with this driver. Each sub-job's entire output
is validated and saved atomically. Merge only when every job is present.
"""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import time

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

names = ('n','target','bound','required')
cases = {14:(14,61,244,61), 15:(15,69,276,69)}
classifications = {14:(14,60,240,60), 15:(15,68,340,68)}


def tasks(params):
    t=params[1]
    return [(k,k,j,min(j+4,t)) for j in range(1,t+1,5)
            for k in range(1,t+1)]


def validate(row, rect, params):
    n,t,b,q=params
    assert tuple(row[key] for key in names) == params
    assert row['gaps'] == list(rect)
    assert type(row['nodes']) is int and row['nodes'] >= 1
    assert row['count'] == len(row['solutions'])
    for a in row['solutions']:
        assert len(a) == n and a[0] == 0 and a[-1] <= b
        gaps = [y-x for x,y in zip(a, a[1:])]
        assert min(gaps) > 0 and max(gaps) <= t and gaps[0] < gaps[-1]
        assert rect[0] <= gaps[0] <= rect[1] and rect[2] <= gaps[1] <= rect[3]
        diffs = {y-x for x,y in combinations(a,2)}
        assert len(diffs) == n*(n-1)//2 and set(range(1,q+1)) <= diffs


def merge(rows, params):
    rectangles=tasks(params)
    t=params[1]
    rows = list(rows)
    assert sorted(tuple(r['gaps']) for r in rows) == sorted(rectangles)
    assert all(sum(i<=a<=j and k<=c<=l for i,j,k,l in rectangles)==1
               for a in range(1,t+1) for c in range(1,t+1))
    for r in rows:
        validate(r, tuple(r['gaps']), params)
    sols = sorted(a for r in rows for a in r['solutions'])
    assert len(sols) == len(set(map(tuple, sols)))
    return {**dict(zip(names, params, strict=True)), 'solutions':sols,
            'nodes':sum(r['nodes'] for r in rows), 'count':len(sols),
            'partitions':len(rows)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("wide", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--marks", type=int, choices=(14,15),default=14)
    parser.add_argument("--plateau", action="store_true",
                        help="classify connected maximizers at t=60 or t=68")
    args = parser.parse_args()
    params = (classifications if args.plateau else cases)[args.marks]
    rectangles = tasks(params)
    n,t,_,_ = params
    prog = args.wide.resolve(strict=True)
    identity = hashlib.sha256(prog.read_bytes()).hexdigest()
    suffix = "-connected" if args.plateau else ""
    directory = args.work / (str(n)+suffix) / identity
    directory.mkdir(exist_ok=True, parents=True)
    os.environ["OMP_NUM_THREADS"]="1"

    def one(rect):
        dest = directory/('-'.join(map(str,rect))+'.json')
        if dest.exists():
            row = json.loads(dest.read_text())
            validate(row, rect, params)
            return row
        output = subprocess.check_output([str(prog), *map(str, params+rect)])
        row = json.loads(output)
        validate(row, rect, params)
        temp = dest.with_suffix('.tmp')
        temp.write_bytes(output)
        temp.replace(dest)
        return row

    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = []
        for k,row in enumerate(pool.map(one, rectangles),1):
            results.append(row)
            if k%25==0 or row['count']:
                print(k, "of", len(rectangles), "completed in order.",
                      sum(r['nodes'] for r in results),"nodes,",
                      sum(r['count'] for r in results),"solutions,",
                      int(time.monotonic()-start),"seconds", flush=True)
    assert identity == hashlib.sha256(prog.read_bytes()).hexdigest()
    summary = merge(results, params)
    (args.work/f'full-{n}-{t}.json').write_text(json.dumps(summary)+'\n')
    (args.work/f'rectangles-{n}{suffix}.jsonl').write_text(
        ''.join(json.dumps(r)+'\n' for r in results))
    print(summary)


if __name__ == "__main__":
    main()
