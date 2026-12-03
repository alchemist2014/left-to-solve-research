"""Cross-check the forced completion search with fixed-root subset enumeration."""
from itertools import combinations, combinations_with_replacement
import importlib.util
import json
from pathlib import Path


def load_forced():
    path=Path(__file__).with_name('balanced.py')
    spec=importlib.util.spec_from_file_location('forced_search',path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.search


def raw(p):
    out=[]
    root=(0,1,p-1)
    for k in range(3,min(8,p)+1):
        for tail in combinations(range(2,p-1),k-3):
            marks=sorted(root+tail)
            counts=[0]*p
            for x,y in combinations_with_replacement(marks,2):
                counts[(x+y)%p]+=1
            if set(counts)<={0,2}:out.append(marks)
    return sorted(out)


if __name__=='__main__':
    stats=[]
    force=load_forced()
    previous={r['prime']:r for r in json.loads(Path(__file__).with_name('results.json').read_text())}
    for p in previous:
        rooted=sorted(force(p,8)['rooted_solutions'])
        assert len(rooted)==previous[p]['rooted']
        if p<=17:assert rooted==raw(p)
        stats.append(dict(p=p,complete_mask_agreement=p<=17,
                          independent_pruned_count_agreement=True,rooted_count=len(rooted)))
    parity=[]
    for p,k in [(13,7),(17,8)]:
        even=0
        max_counts=set()
        for a in combinations(range(p),k):
            r=[0]*p
            for x,y in combinations_with_replacement(a,2):
                r[(x+y)%p]+=1
            if all(t%2==0 for t in r):
                even+=1
                max_counts.add(max(r))
        parity.append(dict(p=p,k=k,even_sets=even,maxima=sorted(max_counts)))
    print(json.dumps(dict(rooted=stats,parity_only=parity),indent=2))
