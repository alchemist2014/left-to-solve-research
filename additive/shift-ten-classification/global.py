"""Exhaustive checks for the globally consistent parity and ordinal arguments."""
import json


def cycle(height):
    width = 1 << height
    # For each gap, enumerate all masks and test the whole overlap independently.
    allowed = []
    for d in range(width + 6):
        allowed.append({m for m in range(width) if all(
            ((m & (x ^ (x+d) ^ d)).bit_count() % 2 == 0) for x in range(width-d))})
    bad = {m for m in range(width) if all(m & (15 << i) for i in range(height-3))}
    cases = possible = eliminated = 0
    first = None
    for k in range(6):
        for l in range(6):
            for first_gap in range(width+6):
                y = width+k-first_gap
                z = width+l-y
                t = width+5-k-z
                ds = (first_gap,y,z,t)
                if min(ds) < 0 or (first_gap == z == 0) or (y == t == 0):
                    continue
                assert t+first_gap == width+5-l
                cases += 1
                for m in bad.intersection(*(allowed[d] for d in ds)):
                    possible += 1
                    # A free parity increment at a disjoint pair can always close the cycle.
                    if max(ds) < width and sum((m & d).bit_count() + 1 for d in ds) % 2:
                        eliminated += 1
                    elif first is None:
                        first = dict(gaps=ds,mask=m)
    if height == 8:
        assert possible > 0 and eliminated == possible and first is None
    return dict(height=height,unpaired_profiles=cases,local_failures=possible,
                excluded_by_cyclic_parities=eliminated,first_remaining=first)


def ranks(h,s):
    W, q = 2**h, 2**s
    M = W*q+5
    N = 2*M
    accepted = multi = free = 0

    def visit(coins, starts, lower):
        nonlocal accepted,multi,free
        if len(coins) < s+1:
            for x in range(lower,M+1):
                new = [(y+x) % N for y in starts]
                if all((u-v) % 2 or min((u-v)%N,(v-u)%N) >= 2*W
                       for u in starts for v in new):
                    visit(coins+[x],starts+new,x+1)
            return
        accepted += 1
        if sum(a%2 for a in coins) < 2:
            return
        multi += 1
        ix = {}
        for p in (0,1):
            row = sorted(x for x in starts if x%2 == p)
            assert len(row)==q
            ix.update({x:i for i,x in enumerate(row)})
        twists = set()
        for i,a in enumerate(coins):
            for p in (0,1):
                inc = {(ix[(x+a)%N] - ix[x]) % q for j,x in enumerate(starts)
                       if x%2==p and not (j>>i)&1}
                assert len(inc)==1
                if a%2 and p:
                    twists.add((inc.pop()-ix[a])%q)
                else:
                    assert inc.pop()==ix[a]
        assert len(twists)==1
        c = twists.pop()
        assert c%2==0
        r = {x:(i+(x%2)*(c//2))%q for x,i in ix.items()}
        for j,x in enumerate(starts):
            assert sum(r[a] for i,a in enumerate(coins) if (j>>i)&1)%q == r[x]
        if M in coins or M-1 in coins:
            return
        free += 1
        assert 1 in coins or M-2 in coins

    visit([], [0], 1)
    return dict(h=h,q=q,completions=accepted,multi_odd=multi,kernel_and_predecessor_free_multi_odd=free)


if __name__=='__main__':
    print(json.dumps(dict(cycles=[cycle(h) for h in (7,8)],
                          ranks=[ranks(h,s) for h in (4,5) for s in (1,2,3)]),indent=2))
