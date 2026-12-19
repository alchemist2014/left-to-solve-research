"""Check exact prefix archives and replay small budgets independently.

Supply a compiled cones.cpp executable as the first argument.
Use --long-reference to check K=6 by Fourier-Motzkin elimination.
"""
import argparse
import json
from pathlib import Path
import subprocess

import enumerate as driver
from reference import Search, tests, test_subsets

if not __debug__:
    raise RuntimeError('Run without Python optimization.')

HERE=Path(__file__).resolve().parent
# One maximum per published budget, beginning at K=2.
EXPECTED=(6,11,14,16,20,22,25,28,31,34)


def accounting(row,i):
    """Check the leaf count in the ternary comparison tree.

    Each free insertion and each skipped insertion adds one branch.
    Each three-way comparison adds two. A cost-five entry belongs
    to exactly one part, including when it is counted as an insertion
    in the skeleton. That skeleton is counted only in part zero.
    """
    source=row['jobs']+(1-row['roots'] if i==0 else 0)
    leaves=row['prunes']+row['terminal']
    assert leaves==source+row['free']+row['skip']+2*row['splits']
    double_heads=row['visits']-row['skip']-sum(row['prefixes'])-source+int(i==0)
    assert double_heads>=0


def compare_budgets(a,b):
    """Every resolved event from budget K gets a free child in K+1.

    Among those events the one-head events also get a skip child.
    The complement consists of double-head events and terminal nodes.
    """
    assert b['K']==a['K']+1
    assert b['free']-b['skip']==a['visits']-a['skip']-sum(a['prefixes'])+a['terminal']
    assert b['closed'][:-1]==a['closed']
    blocked=b['skip']-sum(a['prefixes'])+a['free']+1
    assert 0<=blocked<=a['prunes']


def archives():
    out={}
    for k,length in enumerate(EXPECTED,2):
        rows=[json.loads(s) for s in (HERE/f'sums-{k}.jsonl').read_text().splitlines()]
        for i,r in enumerate(rows):
            accounting(r,i)
        obj=driver.merge(rows,k)
        assert obj==json.loads((HERE/f'max-{k}.json').read_text())
        assert obj['max']==length
        assert obj['max_constraints']<=128 and obj['max_coord']<2**28
        if k>2:
            compare_budgets(out[k-1],obj)
        out[k]=obj
        print(f"K={k}, maximum {length}, {obj['parts']} parts, {obj['visits']:,} visits.")
    return out


def program(path,*args):
    return json.loads(subprocess.check_output([path,*map(str,args)]))


def replay(prog,record):
    for k in range(2,7):
        r=program(prog,k)
        assert driver.merge([r],k)==record[k]
        if k<5:
            continue
        p=7
        parts=[program(prog,k,i,p) for i in range(p)]
        for i,row in enumerate(parts):
            driver.check(row,k,i,p)
            accounting(row,i)
        assert sum(q['jobs'] for q in parts)==r['jobs']
        for key in driver.TOTALS:
            assert sum(q[key] for q in parts)==r[key]
        for key in driver.PEAKS:
            assert max(q[key] for q in parts)==r[key]
        for key in ('prefixes','closed'):
            assert max(len(q[key]) for q in parts)==len(r[key])
            for j,x in enumerate(r[key]):
                assert x==sum(q[key][j] for q in parts if j<len(q[key]))
    print('Reproduced K=2..6 directly and K=5,6 with seven independent parts.')


class RankSearch(Search):
    def __init__(self,k,trace):
        super().__init__(k,trace)
        self.ranks={}

    def extend(self,marks,rows,heads,cost,trace):
        from reference import cap
        if cap(marks,heads):
            key=(len(marks),cost)
            self.ranks[key]=max(self.ranks.get(key,0),len(marks[0]))
        super().extend(marks,rows,heads,cost,trace)


def independent(k):
    s=RankSearch(k,trace=k<=5)
    s.run()
    if k<=5:
        assert k==5 and len(s.signatures)==13396
        test_subsets(s,16)
    for cost in range(2,k+1):
        m=EXPECTED[cost-2]
        assert max(s.profile(cost))==m
        heights=[max(s.ranks.get((n,j),0) for j in range(2,cost+1)) for n in range(2,m+2)]
        assert all(a>=b for a,b in zip(heights[cost-2:],heights[cost-1:]))
        assert all(h<=min(n-1,cost-1) for n,h in enumerate(heights,2))
        assert heights[-1]==0
        print(f"K={cost}, maximum dimensions at lengths 2..{m}: {heights[:-1]}")
    print(f'Fourier-Motzkin maxima through K={k} agree.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program',type=Path)
    parser.add_argument('--long-reference',action='store_true')
    args=parser.parse_args()
    data=archives()
    replay(args.program.resolve(strict=True),data)
    tests()
    independent(5)
    if args.long_reference:
        independent(6)
