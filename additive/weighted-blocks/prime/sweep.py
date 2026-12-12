"""Exact finite tests of the projected cyclotomic obstruction. Python standard library."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, gcd, prod
import json
import sys

PRIMES = (2,3,5,7,11,13,17)
W = ((1,5,8,14,12,16,17), (15,18,10,6,4,20,19), (15,6,17,3,8,14,9))
ARITIES = (2,3,5,7)


def valuation(n,p):
    assert n != 0
    j = 0
    while n%p == 0:
        j += 1
        n //= p
    return j


V = {n:tuple(valuation(n,p) for p in PRIMES) for n in range(1,19)}
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def direction(D):
    """Primitive integral direction from the first two points, or None if rank > 1."""
    differences = [tuple(x-y for x,y in zip(V[d],V[D[0]])) for d in D[1:]]
    u = differences[0]
    v = tuple(j//gcd(*u) for j in u)
    i = next(i for i,t in enumerate(v) if t)
    E = [0]
    for x in differences:
        q,r = divmod(x[i],v[i])
        if r or tuple(q*c for c in v) != x:
            return None
        E.append(q)
    assert E == sorted(set(E))
    return v,tuple(E)


def divide(poly,p,d):
    """Divide by 1+X^d+...+X^((p-1)d), returning None for nonzero remainder."""
    r = poly.copy()
    degree = (p-1)*d
    if len(r)<=degree:
        return None
    q = [0]*(len(r)-degree)
    for i in range(len(q)-1,-1,-1):
        t = r[i+degree]
        q[i] = t
        if t:
            for j in range(p):
                r[i+d*j] -= t
    return None if any(r) else q


def cyclo(Y,p):
    """Return all p-power orders with multiplicity, with a residue-class cross-check."""
    assert len(Y)==len(set(Y))
    F = [0]*(max(Y)-min(Y)+1)
    for y in Y:
        F[y-min(Y)] = 1
    factors = []
    d = 1
    while (p-1)*d < len(F):
        q = divide(F,p,d)
        counts = Counter(y%(d*p) for y in Y)
        balanced = all(counts[r] == counts[(r+d)%(d*p)] for r in counts)
        assert balanced == (q is not None)
        while q is not None:
            factors.append(d*p)
            q = divide(q,p,d)
        d *= p
    if len(Y)==p:
        vals = {valuation(x-y,p) for x,y in combinations(Y,2)}
        assert bool(factors) == (len(vals)==1)
        if factors:
            assert factors == [p**(1+min(vals))]
    return factors


def tile(E):
    """Exact cyclic covers up to the binary-history period bound, fixing a translate at 0."""
    for t in range(len(E),(1<<E[-1])+1,len(E)):
        for extra in combinations(range(1,t),t//len(E)-1):
            C = (0,)+extra
            if len({(e+c)%t for e in E for c in C})==t:
                return t,C
    return None


def classify(D):
    p = len(D)
    assert p in ARITIES
    line = direction(D)
    if line is None:
        for j,w in enumerate(W,1):
            Y = [dot(V[d],w) for d in D]
            if not cyclo(Y,p):
                return 'separating',j
        raise AssertionError(('missing separating obstruction',D))
    v,E = line
    if min(v)<0:
        a = sum(max(0,x) for x in v)
        b = sum(max(0,-x) for x in v)
        w = tuple(b if x>0 else a if x<0 else 1 for x in v)
        assert min(w)>0 and len({dot(w,V[d]) for d in D})==1
        return 'constant',w
    base = prod(r**e for r,e in zip(PRIMES,v))
    g = gcd(*D)
    assert base>=2 and D==tuple(g*base**e for e in E)
    witness = tile(E)
    assert bool(witness)==bool(cyclo(E,p))
    if not witness:
        assert not cyclo([dot(V[d],W[0]) for d in D],p)
    return ('tiles' if witness else 'no_tile'), (g,base,E,witness)


def composite(D):
    primes = [p for p in PRIMES if len(D)%p==0]
    rows = []
    for w in W:
        Y = [dot(w,V[d]) for d in D]
        rows.append([cyclo(Y,p) for p in primes])
    simple = all(f for row in rows for f in row)
    strong = all(len(f)==valuation(len(D),p) for row in rows for p,f in zip(primes,row))
    assert not strong or simple
    return ('missing_prime' if not simple else 'missing_multiplicity' if not strong else 'passes_sample'), rows


EXTRA = (11,17,20,1,9,5,7)

def four(D):
    """Independent necessary-condition screen of all four-term inputs."""
    line = direction(D)
    if line:
        u,E = line
        if min(u)>=0:
            return 'collinear_tile' if tile(E) else 'collinear_no_tile'
        a,b = D[:2]
    elif D[0]*D[3] != D[1]*D[2]:
        for w in W+(EXTRA,):
            if len(cyclo([dot(w,V[d]) for d in D],2)) < 2:
                return 'separating'
        raise AssertionError(D)
    else:
        a,b = D[:2]
        if b%a==0:
            b = D[2]
            if b%a==0:
                assert D==(a,a*(D[1]//a),a*(D[2]//a),a*(D[1]//a)*(D[2]//a))
                return 'integer_rectangle'
    diff = tuple(x-y for x,y in zip(V[b],V[a]))
    pos,neg = sum(max(0,x) for x in diff),sum(max(0,-x) for x in diff)
    projection = tuple(neg if x>0 else pos if x<0 else 1 for x in diff)
    assert min(projection)>0
    assert gcd(*Counter(dot(projection,V[d]) for d in D).values())>1
    return 'common_multiplicity'


def line_json(row):
    return json.dumps(row,separators=(',',':'))


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    for w in W:
        assert min(w)>0 and len({dot(v,w) for v in V.values()})==18
    assert len({dot(v,EXTRA) for v in V.values()})==18
    if len(sys.argv)>1 and sys.argv[1] != '--rows':
        D = tuple(sorted(map(int,sys.argv[1:])))
        assert D and min(D)>0 and max(D)<=18 and len(D)==len(set(D))
        if len(D) in ARITIES:
            kind,witness = classify(D)
            w = W[witness-1] if kind=='separating' else witness if kind=='constant' else W[0]
            Y = [dot(w,V[d]) for d in D]
            print(line_json(dict(D=D,kind=kind,details=witness,w=w,Y=Y,
                 factors=cyclo(Y,len(D)) if kind!='constant' else None)))
        else:
            assert len(D) in (4,6,8)
            print(line_json([D,*composite(D)]))
        return
    digest = sha256()
    prime = {}
    for p in ARITIES:
        counts,first = Counter(),Counter()
        for D in combinations(range(1,19),p):
            kind,v = classify(D)
            counts[kind] += 1
            if kind=='separating':
                first[v]+=1
            row = line_json([D,kind,v])
            digest.update((row+'\n').encode())
            if len(sys.argv)>1:
                print(row)
        assert sum(counts.values())==comb(18,p)
        prime[p] = dict(total=comb(18,p),outcomes=counts,first_obstruction=first)
    if len(sys.argv)>1:
        return
    controls = {}
    for h in (4,6,8):
        cases = Counter(composite(D)[0] for D in combinations(range(1,13),h))
        assert sum(cases.values())==comb(12,h)
        controls[h] = cases
    examples = {}
    for D in [(1,2,3,6),(1,2,3,4,6,12),(1,2,3,4),(1,2,8,16)]:
        examples[str(D)] = composite(D)
    arity4 = Counter(four(D) for D in combinations(range(1,19),4))
    summary = dict(arity4_1_to_18=arity4,extra_projection=EXTRA,primes=PRIMES,projections=W,prime=prime,rows_sha256=digest.hexdigest(),
                   composite_1_to_12=controls,composite_examples=examples)
    print(json.dumps(summary,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
