"""Classify the k=3, L=2 one-deletion failures via edge words.
Only the standard library is required. Invoke without -O.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import gcd
import json

alphabet = 'oaB'
total = (4, 3, 3)

def substocks(stock):
    for x in range(stock[0]+1):
        for y in range(stock[1]+1):
            for z in range(stock[2]+1):
                yield x, y, z

def subtract(stock, part):
    return tuple(i-j for i,j in zip(stock,part))

def words(stock, last=''):
    if not any(stock):
        yield ''
    for j, letter in enumerate(alphabet):
        if stock[j] and letter != last:
            residual = list(stock)
            residual[j] -= 1
            for tail in words(residual, letter):
                yield letter + tail

def canonical(w):
    return min(u[i:]+u[:i] for u in (w,w[::-1]) for i in range(len(w)))

@cache
def cycles(stock, lower=''):
    if not any(stock):
        return ((),)
    choices = []
    for part in substocks(stock):
        if sum(part)<3:
            continue
        for w in words(part):
            if w[0]==w[-1] or w<lower or w!=canonical(w):
                continue
            for rest in cycles(subtract(stock,part), w):
                choices.append((w,)+rest)
    return tuple(choices)

def walk(x, w, a, B):
    labels = {'o':0, 'a':a, 'B':B}
    marks = [x]
    for letter in w:
        marks.append(2*labels[letter]-marks[-1])
    return marks

def scales(path):
    # Endpoint discrepancy for coefficients (1,0) and (0,1).
    u = walk(1,path,1,0)[-1]
    v = walk(0,path,0,1)[-1]-1
    assert u%2 and v%2
    g = gcd(u,v)
    return abs(v)//g, (-u if v>0 else u)//g

def differences(marks):
    return Counter(abs(x-y) for x,y in combinations(marks,2))

def inspect(path, rings, a, B, accepted, free):
    pts = walk(a,path,a,B)
    assert pts[-1]==B
    moving = []
    for w in rings:
        shift = walk(0,w,a,B)[-1]
        if len(w)%2:
            start = shift//2
            rows = walk(start,w,a,B)
            assert rows[-1]==start
            pts.extend(rows[:-1])
        elif shift:
            return 'even_translation'
        else:
            moving.append(w)
    if moving:
        # The two parity classes in a moving ring translate independently
        # of their internal differences as the starting mark varies.
        counts = differences(pts)
        for w in moving:
            rows = walk(0,w,a,B)[:-1]
            counts.update(differences(rows[::2]))
            counts.update(differences(rows[1::2]))
        assert counts[2]==5 and len(moving)==1
        free.append(dict(path=path, rings=rings, midpoints=[a,B], path_marks=pts,
                         forced_pairs_at_two=counts[2]))
        return 'even_gap'
    assert len(pts)==11
    if len(set(pts))!=11:
        return 'coincident_marks'
    if max(differences(pts).values())>4:
        return 'difference_cap'
    d = gcd(*(x-min(pts) for x in pts))
    assert (-2*min(pts))%d==0
    X = sorted((x-min(pts))//d for x in pts)
    s = -2*min(pts)//d
    O = [x for x in X if s-x not in X]
    def sums(removed):
        left = [x for x in X if x not in removed]
        return Counter(x+y for x,y in combinations_with_replacement(left,2))
    counts = sums(())
    T = sorted(t for t in counts if t!=s and counts[t]>3)
    assert len(O)==3 and counts[s]==4 and all(2*x!=s for x in X)
    assert T==sorted((2*m-2*min(pts))//d for m in (a,B))
    assert all(counts[t]==4 for t in T) and max(differences(X).values())==4
    assert all(max(sums([x]).values())>3 for x in X)
    pairs = [p for p in combinations(X,2) if max(sums(p).values())<=3]
    keep = sum(set(p).isdisjoint(O) for p in pairs)
    assert (len(pairs),keep)==(40,16)
    accepted.append(dict(path=path,rings=rings,midpoints=[a,B],
                centered=sorted(pts),A=X,s=s,O=O,T=T,pairs=len(pairs),retain=keep))
    return 'accepted'

def main():
    accepted, free, table = [], [], {}
    for stock in substocks(total):
        if not sum(stock):
            continue
        for path in words(stock):
            if path[0]=='a' or path[-1]=='B':
                continue
            a,B = scales(path)
            for rings in cycles(subtract(total,stock)):
                kind = (len(path), *sorted(map(len,rings)))
                row = table.setdefault(kind,Counter())
                row['total'] += 1
                if abs(B)<=a:
                    row['scale_reject'] += 1
                    continue
                outcome = inspect(path,rings,a,B,accepted,free)
                row[outcome] += 1
    totals = sum(table.values(),Counter())
    assert sum(totals.values())==2*totals['total']
    return dict(by_lengths=[dict(lengths=kind,**table[kind]) for kind in sorted(table)],
                totals=totals, moving_cycle_cases=free, accepted=accepted)

if __name__=='__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    print(json.dumps(main(),sort_keys=True,indent=2))
