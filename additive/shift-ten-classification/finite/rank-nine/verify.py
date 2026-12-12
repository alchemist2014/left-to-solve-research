"""Independently verify all positive witnesses and reported orbit counts, with exact integer subset sums."""
import hashlib
import itertools
import json
import math
from pathlib import Path

here = Path(__file__).resolve().parent

def read(name):
    return json.loads((here / name).read_text())

def check_rank(n, records):
    modulus = (1 << n) + 10
    M = modulus // 2
    units = [x for x in range(1,modulus) if math.gcd(x,modulus) == 1]
    def orbit(t):
        return {tuple(sorted(min((k*x)%modulus,(-k*x)%modulus) for x in t)) for k in units}
    predicted = set()
    for tail in itertools.product(range(5), repeat=4):
        if any(a < sum(tail[:i]) for i,a in enumerate(tail)) or not any(a%2 for a in tail):
            continue
        increments = (0,)*(n-4) + tail
        t = tuple((1 << i)+a for i,a in enumerate(increments))
        predicted.add(min(orbit(t)))
    found = {tuple(t) for record in records for t in record['orbits']}
    assert predicted <= found and len(predicted) == 12
    explicit = set()
    for rep in found:
        covered = orbit(rep)
        assert rep == min(covered)
        assert not explicit.intersection(covered)
        for t in covered:
            assert len(set(t)) == n and M not in t and sum(x%2 for x in t)>=2
            sums = {0}
            for x in t:
                old = len(sums)
                sums |= {(x+y)%modulus for y in sums}
                assert len(sums)==2*old
        explicit |= covered
    expected = {7:(1,286),8:(0,648),9:(0,1008)}
    assert (len(found-predicted),len(explicit))==expected[n]
    return dict(rank=n, checked_orbits=len(found), first_kind=len(predicted),
                other_orbits=sorted(found-predicted), disjoint_signed_sets=len(explicit),
                ordinary_sets=len(explicit)*(1<<n))

ranks=[check_rank(7,[read('rank7.json')]),check_rank(8,[read('rank8.json')])]
low=read('rank9-low.json'); high=read('rank9-high.json')
assert low['second_range']==[2,6] and high['second_range']==[7,260]
ranks.append(check_rank(9,[low,high]))
extra = {}
for n in (7,8):
    control=read(f'rank{n}-sieve.json')
    assert control['orbits']==read(f'rank{n}.json')['orbits']
    extra[f'rank{n}-sieve']=dict(visited_roots=control['visited_roots'],leaves=control['leaves'],states=sum(control['nodes']))
for name in ['rank9-full','rank9-high-nosieve']:
    path=here/(name+'.json')
    if path.exists() and path.stat().st_size:
        record=read(path.name)
        dataset=low['orbits']+high['orbits'] if name=='rank9-full' else high['orbits']
        assert sorted(dataset)==sorted(record['orbits'])
        extra[name]=dict(visited_roots=record['visited_roots'],leaves=record['leaves'],states=sum(record['nodes']))
if 'rank9-high-nosieve' in extra:
    extra['rank9-combined-nosieve']=dict(visited_roots=low['visited_roots']+extra['rank9-high-nosieve']['visited_roots'],leaves=low['leaves']+extra['rank9-high-nosieve']['leaves'],states=sum(low['nodes'])+extra['rank9-high-nosieve']['states'])
files=[p for p in here.iterdir() if p.suffix in {'.cpp','.inc','.sh','.py'} or p.name.startswith('rank') and p.suffix=='.json' and p.stat().st_size]
print(json.dumps(dict(ranks=ranks,other_replays=extra,sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}),indent=2))
