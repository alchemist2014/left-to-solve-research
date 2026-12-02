"""Exact transition, collision and word-count checks for a bounded odd shift."""
from collections import Counter
from itertools import product
import json


def update(state, w):
    out = []
    for c in state:
        if c % 2:
            if c < w:
                return None
            out.extend(((c-w)//2, (c+w)//2))
        else:
            out.extend((c//2, c//2))
    return tuple(sorted(x for x in out if x))


def accepted(t, word):
    state = (t,)
    loops = []
    increases = 0
    for w in word:
        nxt = update(state, w)
        if nxt is None:
            return False
        assert sum(nxt) == t
        if len(nxt) == len(state):
            assert nxt == state and all(x == w for x in state)
            if not loops or loops[-1] != w:
                if loops:
                    assert loops[-1] % w == 0 and loops[-1] > w
                loops.append(w)
        else:
            assert len(nxt) > len(state)
            increases += 1
        state = nxt
    assert increases < t
    return True


def by_subset_sums(t, word, h):
    q = len(word)
    modulus = (1 << (q+h))+t
    sums = {0}
    coins = [w << i for i,w in enumerate(word)]
    coins.extend(1 << i for i in range(q,q+h))
    for coin in coins:
        shifted = {(a+coin) % modulus for a in sums}
        if shifted & sums:
            return False
        sums.update(shifted)
    return True


def states(t):
    pending = [(t,)]
    runs = {}
    while pending:
        state = pending.pop()
        if state in runs:
            continue
        out = Counter()
        for w in range(1,t+1,2):
            target = update(state,w)
            if target is not None:
                out[target] += 1
        assert out.get(state,0) <= 1
        runs[state] = out
        pending.extend(out)
    return runs


def main():
    total = exact = 0
    for t in (3,5,7,9,11):
        h = (2*t).bit_length()
        for q in range(0,6):
            for word in product(range(1,t+1,2), repeat=q):
                result = accepted(t,word)
                assert result == by_subset_sums(t,word,h), (t,word)
                total += 1
                exact += result
    graphs = []
    for t in range(1,32,2):
        edges = states(t)
        # Dynamic counting of visited stationary states in increasing positive-cardinality order.
        bottom = {}
        for s in sorted(edges, key=len, reverse=True):
            bottom[s] = int(s in edges[s]) + max([bottom[z] for z in edges[s] if z!=s],default=0)
        counts = {(t,):1}
        for _ in range(128):
            nxt = Counter()
            for s,n in counts.items():
                for z,m in edges[s].items():
                    nxt[z] += n*m
            counts=nxt
        factors = 0
        a=t
        for prime in range(2,t+1):
            while a%prime == 0:
                a//=prime
                factors+=1
        assert bottom[(t,)] == factors+1
        graphs.append(dict(t=t,reachable_states=len(edges),most_plateaus=bottom[(t,)],
                           exact_words_length_128=sum(counts.values())))
    print(json.dumps(dict(words_checked=total,exact_words=exact,graphs=graphs),indent=2))


if __name__=='__main__':
    main()
