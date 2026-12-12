"""Complete two-track calculation for the even triple (-3,1,9).

State after time i: histories of A and C, newest bit first, and five
indicators for the already used degree-two masks. The reward is one when
a new A mark has no A mark 14 units earlier.
"""
from collections import defaultdict
from itertools import product


def bits(seq, positions):
    return sum(((seq >> i) & 1) << j for j,i in enumerate(positions))


def mark(flag, present, mask, special):
    if not present:
        return flag if mask.bit_count() <= 1 else None
    if mask.bit_count() == 3:
        return flag
    if mask not in special or flag & special[mask]:
        return None
    return flag | special[mask]


def moves(state, t=1):
    # For t>0 the same transitions are used at all times.
    a,c,flags = state
    aa = (0,1) if t > 0 else (int(t == 0),)
    cc = (1,) if t in (-3,0) else (0,1)
    for x,y in product(aa,cc):
        A,C = 2*a+x,2*c+y
        ma = bits(C,(0,3,4,12))
        mc = bits(A,(12,9,8,0))
        if t == 0 and ma != 3:
            continue
        f = mark(flags, x, ma, {3:0} if t == 0 else {6:1,10:2})
        if f is None:
            continue
        f = mark(f, C >> 12, mc, {3:4,6:8,10:16})
        if f is None:
            continue
        reward = int(x and not (A >> 14))
        yield (A % 16384, C % 4096, f), reward


def empty(state):
    a,c,_ = state
    return a % 4096 == c == 0


starts = [(0,0,0)]
for t in range(-3,1):
    starts = [s for prev in starts for s,_ in moves(prev,t)]
queue = starts[:]
seen = set(starts)
edges = {}
rev = defaultdict(list)
for s in queue:
    edges[s] = [] if empty(s) else list(moves(s))
    for y,w in edges[s]:
        rev[y].append(s)
        if y not in seen:
            seen.add(y)
            queue.append(y)
ends = [x for x in queue if empty(x) and x[2] == 31]
todo = ends[:]
good = set(todo)
for y in todo:
    for x in rev[y]:
        if x not in good:
            good.add(x)
            todo.append(x)

# Compute upper potentials by relaxation. Their verification below is
# sufficient even if the accepting paths contain arbitrary cycles.
P = {x:1 for x in starts if x in good}
for _ in range(len(good)):
    for x,p in P.copy().items():
        for y,w in edges[x]:
            if y in good:
                P[y] = max(P.get(y,0), p+w)
assert P.keys() == good and ends
assert all(P[x] >= 1 for x in starts if x in good)
assert all(P[y] >= P[x]+w for x in good for y,w in edges[x] if y in good)
assert max(P[x] for x in ends) == 7
# The prefix through 0 contains just one X mark. All accepting paths to
# a given viable state have the same X count modulo seven.
R = {x:1 for x in starts if x in good}
work = list(R)
for x in work:
    for y,w in edges[x]:
        if y in good:
            r = (R[x] + (y[0] & 1)) % 7
            if y not in R:
                R[y] = r
                work.append(y)
            assert R[y] == r
assert R.keys() == good and all(R[x] == 0 for x in ends)
print('reachable',len(queue),'arcs',sum(map(len,edges.values())),
      'coaccessible',len(good),'accepting',len(ends),'max',max(P[x] for x in ends))
print('id A C flags potential residue initial final successors(id:reward)')
for i,x in enumerate(todo):
    out = [str(todo.index(y))+':'+str(w) for y,w in edges[x] if y in good]
    print(i,*x,P[x],R[x],int(x in starts),int(x in ends),*out)
