"""Validate the research bundle, with optional replay of expensive searches.

Use Python 3.10+ and a C++20 compiler implementing unsigned 128-bit integers.
Run the program under nice -n 19. No network or third-party Python packages.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from partition import merge, cases, classifications
from test_witness import run


if not __debug__:
    raise RuntimeError("Run without Python optimization.")

ROOT=Path(__file__).resolve().parents[1]
RUNS=ROOT/"runs"
small=(1,3,6,9,13,18,21,28,37,45,47,60,60)
orbit_counts=(1,1,1,2,2,2,1,3,1,1,1,1)
python=[sys.executable,"-B"]


def execute(*args):
    subprocess.run(list(map(str,args)), check=True, cwd=ROOT)


def record(n,t):
    return json.loads((RUNS/f"full-{n}-{t}.json").read_text())


def archives(include_long=True):
    text=(ROOT/"differences/differences.tex").read_text()
    data={}
    for line in text.splitlines():
        match=re.fullmatch(r"(\d+)&(\d+)&([0-9, ]+)\\\\",line.strip())
        if match:
            n,l,A=match.groups()
            n,l=int(n),int(l)
            a=list(map(int,A.split(',')))
            assert len(a)==n and run(a)==l
            assert n not in data
            data[n]=(l,a)
    assert tuple(data[n][0] for n in range(2,15))==small
    base=data[13][1]
    old={y-x for x in base for y in base if x<y}
    allowed=[]
    for gap in range(61,65):
        if old.isdisjoint(x+gap for x in base):
            allowed.append([-gap]+base)
        if old.isdisjoint(base[-1]+gap-x for x in base):
            allowed.append(base+[base[-1]+gap])
    assert allowed==[data[14][1]] and allowed[0][-1]==197
    print("Exactly one extension of the displayed 13-mark ruler with isolated gap 61 to 64. Span 197.")
    for n, expected in enumerate(orbit_counts, 2):
        t,a=data[n]
        d=record(n,t)
        assert (d["n"],d["target"],d["bound"])==(n,t,3*t)
        sols=d["solutions"]
        assert d["count"]==expected==len(sols)==len(set(map(tuple,sols)))
        assert a in sols and d['nodes']>0
        for marks in sols:
            assert len(marks)==n and marks[-1]<=3*t and run(marks)==t
            gaps=[y-x for x,y in zip(marks,marks[1:])]
            assert max(gaps)<=t and (n==2 or gaps[0]<gaps[-1])
    print("Maximizers through n=13, up to translation and reflection:",orbit_counts)
    params=[(12,61,122,60),(12,60,120,59),(13,69,138,68),
            (12,68,136,65),(13,68,204,67)]
    for n,t,b,q in params:
        obj=json.loads((RUNS/f"near-{n}-{t}.json").read_text())
        assert (obj['n'],obj['target'],obj['bound'],obj['required'])==(n,t,b,q)
        assert obj['solutions']==[] and obj['count']==0 and obj['nodes']>0
    jobs=[(cases[14],"14")]
    if include_long:
        jobs += [(classifications[14],"14-connected"),(cases[15],"15"),
                 (classifications[15],"15-connected")]
    for params,field in jobs:
        n,t,_,_=params
        lines=(RUNS/f"rectangles-{field}.jsonl").read_text().splitlines()
        summary=merge((json.loads(x) for x in lines),params)
        assert summary == record(n,t)
        print(f"n={n}, t={t}, {len(lines)} rectangles, "
              f"{summary['nodes']:,} nodes, {summary['count']} solutions.")
    assert not record(14,61)["solutions"]
    if include_long:
        assert set(data)==set(range(2,16))
        assert data[15][0]==68
        assert record(14,60)["count"]==0
        assert record(15,69)["count"]==0
        marks=data[15][1]
        normalized=min(marks,[marks[-1]-x for x in reversed(marks)])
        listed=record(15,68)['solutions']
        assert listed==[normalized] and run(normalized)==68 and normalized[-1]==183
    raw=text.split(r"\begin{verbatim}")[-1].split(r"\end{verbatim}")[0]
    entries=[]
    for row in raw.splitlines():
        if row.strip():
            j,*v=map(int,row.split())
            assert j==len(entries)
            entries+=v
    assert len(entries)==195 and entries==list(map(int,(ROOT/"fourier/weights.txt").read_text().split()))
    print("All table witnesses and 195 printed weights agree. Checked archived partitions and summaries.")


def replay(search,wide):
    for item in sorted(RUNS.glob("*.json")):
        d=json.loads(item.read_text())
        n=d['n']
        if n>=14:
            continue
        args=[str(d[k]) for k in ("n","target","bound")]
        if "required" in d:
            args.append(str(d["required"]))
        program=wide if "required" in d else search
        actual=json.loads(subprocess.check_output([program,*args]))
        assert actual==d, item.name
        print("Reproduced",item.name,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="also recompute the archived full and near runs through 13 marks")
    parser.add_argument("--rebuild-example", action="store_true",
                        help="also regenerate the large witness and compare")
    parser.add_argument("--sanitize", action="store_true",help="enable C++ undefined behavior checks")
    parser.add_argument("--boxes", action="store_true",
                        help="also repeat the three large finite searches for the dimension theorem")
    args=parser.parse_args()
    archives()
    with tempfile.TemporaryDirectory(prefix="sidon-verify-") as work:
        temp=Path(work)
        flags=["-std=c++20","-O3","-Wall","-Wextra"]
        if args.sanitize:
            flags+=["-fsanitize=undefined","-fno-sanitize-recover=all"]
        for prog in ("search","wide"):
            execute(os.environ.get("CXX","g++"), *flags, f"runs/{prog}.cpp", "-o", temp/prog)
        execute(os.environ.get("CXX","g++"), *flags, "prefixes/cones.cpp", "-o", temp/"cones")
        extra=["--long-reference"] if args.replay else []
        execute(*python,"prefixes/check.py",temp/"cones",*extra)
        execute(*python,"checks/test_runs.py",temp/"search")
        execute(*python,"checks/test_wide.py",temp/"wide")
        for f in ("orders/check.py","growth/check.py","prefixes/growth.py","prefixes/wedges.py","ternary/check.py","ternary/independent.py",
                  "ternary/sharp.py","ternary/three.py","ternary/rank.py","ternary/flag.py",
                  "checks/test_moments.py","checks/test_period.py","checks/test_witness.py",
                  "checks/test_cyclic.py","fourier/certificate.py",
                  "residues/check.py","residues/check_labels.py","residues/check_mod8.py","residues/check_power.py",
                  "extraction/check.py","power/rates.py","power/local_check.py","power/compression.py"):
            execute(*python, f)
        example=temp/"witness.json"
        extra=["--build", example] if args.rebuild_example else []
        execute(*python,"repair/construct.py", *extra)
        if extra:
            assert json.loads(example.read_text())==json.loads((ROOT/"repair/witness.json").read_text())
            print("Large example reproduced.")
        if args.boxes:
            for program in ("pair14","ideals","denominators"):
                execute(os.environ.get("CXX","g++"), *flags,
                        f"ternary/boxes/{program}.cpp", "-o", temp/program)
                execute(temp/program)
        if args.replay:
            replay(temp/"search",temp/"wide")
    print("PASS. No Lean execution or infinite-theorem verification by this script.")


if __name__=="__main__":
    main()
