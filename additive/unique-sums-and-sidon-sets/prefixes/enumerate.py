"""Partition or inspect a prefix computation. Python 3.10+, no dependencies.

Each partition reproduces the initial tree up to the fifth singleton. The
workers then visit disjoint subtrees. Part zero also counts the initial tree.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("Run without Python optimization")

PARTS = {k:1 for k in range(2,8)} | {8:16,9:64,10:256,11:512,12:1024}
TOTALS = ('visits','splits','terminal','prunes','free','skip')
PEAKS = ('max_constraints','max_rays','max_coord')


def verify_marks(marks, k):
    assert marks[0] == 0 and all(type(x) is int for x in marks)
    assert all(a<b for a,b in zip(marks,marks[1:]))
    counts=Counter(a+b for a,b in combinations_with_replacement(marks,2))
    assert max(counts.values())<=2
    singles=sorted(a for a,n in counts.items() if n==1 and a<=marks[-1])
    assert len(singles)<=k
    return singles


def check(row, k, i, p):
    assert (row['K'],row['part'],row['parts'])==(k,i,p)
    assert row['roots']==(3810 if k>=5 else 0)
    assert row['jobs']==len(range(i,row['roots'],p))
    assert len(row['closed'])==k+1 and sum(row['closed'])==row['terminal']
    m=row['max']
    assert m==len(row['witness'])==len(row['prefixes'])-1
    assert row['prefixes'][:2]==[0,0] or row['prefixes']==[0]
    for x in [row[key] for key in TOTALS+PEAKS]+row['closed']+row['prefixes']:
        assert type(x) is int and x>=0
    if m:
        assert row['prefixes'][m]>0
        verify_marks(row['witness'],k)
    assert row['visits']>0 or not row['jobs']


def merge(rows,k):
    p=PARTS[k]
    assert len(rows)==p
    for i,row in enumerate(rows):
        check(row,k,i,p)
    assert sum(r['jobs'] for r in rows)==rows[0]['roots']
    m=max(r['max'] for r in rows)
    marks=min((r['witness'] for r in rows if r['max']==m),key=lambda a:(a[-1],a))
    singles=verify_marks(marks,k)
    assert len(singles)==k
    summary={'K':k, 'parts':p, 'roots':rows[0]['roots'], 'max':m, 'witness':marks,
             'singletons':singles}
    for key in TOTALS:
        summary[key]=sum(r[key] for r in rows)
    for key in PEAKS:
        summary[key]=max(r[key] for r in rows)
    for key,length in [('prefixes',m+1),('closed',k+1)]:
        summary[key]=[sum(r[key][j] for r in rows if len(r[key])>j) for j in range(length)]
    assert summary['prefixes'][2]==1 and min(summary['prefixes'][2:])>0
    return summary


def text(obj):
    return json.dumps(obj,separators=(',',':'))+'\n'


def compute(prog, work, k, workers):
    p=PARTS[k]
    exe=prog.resolve(strict=True)
    digest=sha256(exe.read_bytes()).hexdigest()
    cache=work/digest/str(k)
    cache.mkdir(parents=True,exist_ok=True)

    def one(i):
        target=cache/f'{i}.json'
        if target.exists():
            row=json.loads(target.read_bytes())
            check(row,k,i,p)
            return i,row
        job=json.loads(subprocess.check_output([exe,str(k),str(i),str(p)]))
        check(job,k,i,p)
        temporary=target.with_suffix('.tmp')
        temporary.write_text(text(job))
        temporary.replace(target)
        return i,job

    result=[None]*p
    with ThreadPoolExecutor(max_workers=workers) as pool:
        posted=[pool.submit(one,i) for i in range(p)]
        for done, future in enumerate(as_completed(posted),1):
            i,row=future.result()
            result[i]=row
            if done%16==0:
                print(k, done, 'of', p, 'parts complete.',flush=True)
    assert digest==sha256(exe.read_bytes()).hexdigest()
    summary=merge(result,k)
    (work/f'sums-{k}.jsonl').write_text(''.join(text(r) for r in result))
    (work/f'max-{k}.json').write_text(text(summary))
    print(k, summary['max'], summary['visits'], summary['witness'], flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('work', type=Path)
    parser.add_argument('budgets', type=int,nargs='+',choices=PARTS)
    parser.add_argument('--workers',type=int,default=4)
    args=parser.parse_args()
    for budget in args.budgets:
        compute(args.executable,args.work,budget,args.workers)
