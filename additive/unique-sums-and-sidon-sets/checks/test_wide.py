"""Direct tests for partial coverage, large masks and the gap partitions."""
from itertools import combinations, product
import json
import subprocess
import sys


if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def acceptable(a, t, q, bound):
    ds = [v-u for u, v in combinations(a, 2)]
    gaps = [v-u for u, v in zip(a, a[1:])]
    return (max(gaps) <= t and min(gaps) > 0 and gaps[0] < gaps[-1]
            and a[-1] <= bound and a[0] == 0 and len(set(ds)) == len(ds)
            and sum(d <= t for d in ds) >= q)


def call(n, t, bound, q, *rect):
    args = (n, t, bound, q, *rect)
    output = subprocess.check_output([sys.argv[1], *map(str, args)])
    row = json.loads(output)
    assert [row[k] for k in ("n","target","bound","required")] == list(args[:4])
    assert row.get("gaps",[]) == list(rect)
    vals = {tuple(a) for a in row["solutions"]}
    assert len(vals) == row["count"] == len(row["solutions"])
    assert all(len(a)==n and acceptable(a,t,q,bound) for a in vals)
    return vals


def main():
    small = split = large = 0
    for n in range(3,7):
        for t in range(1, n*(n-1)//2+2):
            b = min(17, 3*t+1)
            for q in {1, max(1, t-1), t}:
                ref = {(0,)+tail for tail in combinations(range(1,b+1), n-1)
                       if acceptable((0,)+tail,t,q,b)}
                assert call(n,t,b,q) == ref
                small += 1
            if 4 <= t <= 9:
                q = min(t,3)
                expected = call(n,t,b,q)
                pieces = [(1,t//2),(t//2+1,t)]
                sets = [call(n,t,b,q,*x,*y) for x,y in product(pieces,repeat=2)]
                assert set.union(*sets) == expected and sum(map(len,sets)) == len(expected)
                split += 1
    # Fix two gaps. Fill up to two more by brute force, comparing against
    # 64- and 128-bit mask boundaries and spans above 255.
    overflow = 0
    for t in (63,64,65,69,126,127):
        for bound in (191,255,256,276,383):
            for x,y in ((1,t-1),(t//2, t-4), (t-8,t-2)):
                q=4
                ref=set()
                for u,v in product(range(1,t+1), range(x+1,t+1)):
                    a=(0,x,x+y,x+y+u,x+y+u+v)
                    if acceptable(a,t,q,bound):
                        ref.add(a)
                vals=call(5,t,bound,q,x,x,y,y)
                assert vals==ref, (t,bound,x,y)
                overflow += sum(a[-1]>255 for a in vals)
                large += 1
    assert overflow>0
    for invalid in [(2,1,1,1),(3,0,5,1),(3,128,40,2),(4,5,384,2),
                    (4,4,60,5),(4,4,60,4,2,1,1,4),(3,2,4,2,1,2,1,3)]:
        result=subprocess.run([sys.argv[1],*map(str,invalid)],capture_output=True)
        assert result.returncode==2
    print(f"Matched {small} direct partial/full enumerations, {split} partitions, "
          f"{large} wide-gap tests including {overflow} solutions of span >255. "
          "Rejected 7 invalid argument lists.")


if __name__ == "__main__":
    main()
