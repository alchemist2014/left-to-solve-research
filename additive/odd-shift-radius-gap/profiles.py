"""Canonical shift-nine carry profiles after moving all initial 9 loops to the end."""
from functools import lru_cache
from itertools import product
import json

def advance(state,letter):
    out=[]
    for x in state:
        if x%2 and x<letter: return ()
        d=letter if x%2 else 0
        out.extend(y for y in ((x+d)//2,(x-d)//2) if y)
    return tuple(sorted(out))

@lru_cache(None)
def loopless(state):
    if state==(1,)*9: return [()]
    words=[]
    for w in range(1,10,2):
        nxt=advance(state,w)
        if nxt and nxt!=state:
            words.extend((w,)+tail for tail in loopless(nxt))
    return words

def trace(word):
    state=(9,)
    for i,w in enumerate(word):
        state=advance(state,w)
        if state==(3,3,3): return i+1

def canonical(n):
    words=set()
    paths=loopless((9,))
    for word in paths:
        mark=trace(word)
        for repeats in range(n-len(word)+1) if mark is not None else (0,):
            raw=word if mark is None else word[:mark]+(3,)*repeats+word[mark:]
            if len(raw)<=n: words.add(raw+(1,)*(n-len(raw)))
    return sorted(words)

if __name__=='__main__':
    paths=loopless((9,))
    print(json.dumps({'paths':len(paths),'via_3':[''.join(map(str,w)) for w in paths if trace(w)],
                       'other':[''.join(map(str,w)) for w in paths if not trace(w)]},indent=2))
