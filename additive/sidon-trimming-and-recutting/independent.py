"""Direct difference-packing search and independent cyclic trimming enumeration."""
from itertools import combinations
import json


def mark_set(v, n, seed):
    seed = set(seed)
    def differences(marks):
        return {(b-a) % v for a in marks for b in marks if a != b}
    def extend(marks, used, lower):
        if len(marks) == n:
            return sorted(marks)
        for x in range(lower, v):
            if x in seed:
                continue
            ins = {(x-a) % v for a in marks} | {(a-x) % v for a in marks}
            if len(ins) == 2*len(marks) and used.isdisjoint(ins):
                result = extend(marks | {x}, used | ins, x+1)
                if result:
                    return result
    return extend(seed, differences(seed), 2)


def losses(points, k):
    lo, hi = min(points), max(points)
    size = hi-lo+1-k
    return [sum(not shift <= x < shift+size for x in points)
            for shift in range(lo,lo+k+1)]


def check(q):
    v=q*q+q+1
    p=mark_set(v,q+1,{0,1,3})
    assert p is not None
    b=sorted((x-1)%v for x in p)
    a=b+[v]
    assert len({x-y for x,y in combinations(a,2)})==len(a)*(len(a)-1)//2
    assert min(losses(a,3))==2
    span=min(max((x-i)%v for x in b)-min((x-i)%v for x in b) for i in range(v))
    assert 2*(v-span)>=3*q+2
    placements=0
    if q==8:
        for k in range(4,9):
            pts=[(x-1)%v for x in p]
            assert min(losses(pts,k))>=1
            assert span<=max(pts)-min(pts)-k
            placements+=k+1
    return {'q':q,'directly_found_normalized_marks':p,'minimum_trim_loss_at_three':min(losses(a,3)),
            'largest_gap':v-span,'additional_window_positions':placements}


if __name__=='__main__':
    print(json.dumps([check(q) for q in (2,3,5,8)],indent=2))
