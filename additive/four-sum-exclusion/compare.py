"""Compare the complete inventories in both coordinate conventions."""
from pathlib import Path
from collections import Counter

def rows(path, width):
    for line in Path(path).read_text().splitlines():
        row = tuple(map(int,line.split()))
        assert len(row)==width
        yield row

keys = {}
totals = Counter()
left = list(rows('data/cases.txt',12))
runs = list(rows('data/ball.txt',13))
assert len(left)==len(runs)==6158
for idx,(case,res) in enumerate(zip(left,runs)):
    row,k,e,*vectors = case
    h,f,g = (tuple(vectors[i:i+3]) for i in range(0,9,3))
    assert row==idx==res[0] and k==res[1]
    if k==0:
        rep = tuple(tuple(int(i in h[:a]) for i in range(3)) for a in (1,2,3))
    elif k==1:
        assert all(sum(a*b for a,b in zip(h,r))==0 for r in (f,g))
        rep = (*sorted((f,g)),(0,0,0))
    else:
        rep = (h,f,g)
    key = (k,e,*rep)
    assert key not in keys
    keys[key] = res[6::3]
    totals[k] += sum(res[4::3])
assert Counter(key[0] for key in keys)=={0:12,1:1200,2:4946}
assert {key[2]:bits for key,bits in keys.items() if any(bits)}=={
    (1,3,8):(1,0,0), (3,1,2):(1,1,1)}
assert all(k==2 and e==0 for (k,e,*_),bits in keys.items() if any(bits))
rcounts=Counter()
for row in rows('alternative/all-results.txt',15):
    k,idx,e = row[:3]
    key = (k,e,row[3:6],row[6:9],row[9:12])
    assert all(row[12:]) and tuple(int(a>0) for a in row[12:])==keys.pop(key)
    rcounts[k] += sum(map(abs,row[12:]))
assert not keys
for k in range(3):
    print('stage',k,'calls',totals[k],'alternative',rcounts[k])
print('All 18474 outcomes agree.')
