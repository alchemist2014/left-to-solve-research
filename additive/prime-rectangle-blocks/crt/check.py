"""Exact tests for the last-active-zero construction. Python 3.9+."""
from collections import Counter
from itertools import combinations, product
from json import dumps
from math import gcd, isqrt


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def activity(b):
    # Every positive shift a is equivalent to one of 1,...,b.
    result = set()
    for a in range(1,b+1):
        patterns = [X for X in product(range(2),repeat=b)
                    if all(X[i]+X[(i+a)%b]==1 for i in range(b))]
        d = gcd(a,b)
        assert len(patterns)==(0 if (b//d)%2 else 2**d)
        result.update(patterns)
    return sorted(result)


def positions(b):
    result = set()
    for X in activity(b):
        for x in range(b):
            if X[x]:
                E = tuple(i for i in range(2*b) if X[(x+1+i)%b])
                assert len(E)==b and b-1 in E
                result.add(E)
    return sorted(result)


def transitions(b):
    # Initial row arbitrary on active columns below 2b, one thereafter.
    # Boundary on [0,b) arbitrary and constant from row 1.
    count = 0
    seen = set()
    for X in activity(b):
        active = [i for i in range(2*b) if X[i%b]]
        edge = [i for i in range(b) if X[i]]
        for bits in product(range(2),repeat=b+b//2):
            first = list(X)*14
            boundary = [0]*b
            for i,w in zip(active,bits):
                first[i]=w
            for i,w in zip(edge,bits[b:]):
                boundary[i]=w
            rows = [first]
            for y in range(11):
                rows.append(boundary+[X[x%b]-v for x,v in enumerate(rows[-1][:-b])])
            # Above x >= 2b+4b the propagated initial row is the all-one
            # active tail. Room remains to test three full diagonal shifts.
            y = 4
            assert rows[y][6*b:]==list(X)*8
            assert any(X[i%b] and not rows[y][i] for i in range(2*b))
            last = max(i for i,v in enumerate(rows[y]) if X[i%b] and not v)
            E = tuple(i for i in range(2*b) if X[(last+1+i)%b])
            assert len(E)==b and b-1 in E
            for k in range(4):
                start = last+1+2*b*k
                assert all(rows[y+2*k][start+i]==1 for i in E)
                assert rows[y+2*k+1][start+b-1]==1
            seen.add(E)
            count += 1
    assert seen==set(positions(b))
    return dict(b=b,activity_patterns=len(activity(b)),arrays=count,relative_masks=len(seen))


def digits(p,q,b,E):
    m = p**(2*b)
    bonus = b-1
    ordinary = [e for e in E if e!=bonus]
    assert len(ordinary)==b-1
    L = min(q,p**(b-1))
    result = []
    for u in range(L):
        # Inject ordinary vectors into residues modulo q in reverse order.
        base = sum(((u//p**i)%p)*p**e for i,e in enumerate(ordinary))
        for j in range(p):
            x,y = base+j*p**bonus, (L-1-u)+q*((u+j)%q)
            z = y+q*q*(((x-y)*pow(q*q,-1,m))%m)
            assert 0<=z<m*q*q and z%m==x and z%(q*q)==y
            result.append(z)
    assert len(set(result))==len(result)==p*L
    assert len(result)**4>m*q*q
    return result


def verify(p,q,b,E,words):
    D = p**(2*b)*q*q
    stats = Counter()
    for x,y in combinations(words,2):
        n = abs(x-y)
        assert n
        k = 0
        while n%D==0:
            n //= D
            k += 1
        # Classify the actual difference by its two valuations, without
        # using either vector label or the order in which it was generated.
        i = 0
        while n%p==0:
            i += 1
            n //= p
        assert i in E
        if n%q:
            stats["at_y"] += 1
        else:
            assert i==b-1 and n%(q*q)
            stats["at_next_y"] += 1
        stats["later_block"] += k>0
    return stats


def test_range(p,b):
    Q = [q for q in range(max(p,p**(b-2))+1,p**b) if prime(q)]
    stats = Counter()
    for q in Q:
        for E in positions(b):
            D = digits(p,q,b,E)
            counts = verify(p,q,b,E,D)
            assert counts["at_next_y"]==min(q,p**(b-1))*p*(p-1)//2
            stats.update(counts)
            stats["codes"] += 1
    return dict(p=p,b=b,primes=Q,**stats)


def example():
    p,q,b = 2,5,4
    E = tuple(i for i in range(2*b) if i%2)
    D = p**(2*b)*q*q
    code = digits(p,q,b,E)
    words = [i+D*j+D*D*k for i,j,k in product(code,repeat=3)]
    assert len(set(words))==1000 and min(words)>=0 and max(words)<D**3
    return dict(modulus=D,positions=E,code=sorted(code),word_count=len(words),
                **verify(p,q,b,E,words))


def square_rows():
    b = 4
    stats = Counter()
    patterns = set()
    for mask in product((0,1),repeat=4):
        if all(mask[n]+mask[(n+2)%4]==1 for n in range(4)):
            assert sum(mask[n]*mask[(n+1)%4] for n in range(4))==1
            stats["periodic_masks"] += 1
    for X in activity(b):
        active = [x for x in range(2*b) if X[x%b]]
        edge = [x for x in range(b) if X[x]]
        halves = []
        # Even- and odd-numbered rows satisfy independent recurrences.
        for bits in product(range(2),repeat=len(active)+len(edge)):
            first = list(X)*14
            left = [0]*b
            for x,u in zip(active,bits):
                first[x]=u
            for x,u in zip(edge,bits[len(active):]):
                left[x]=u
            rows = [first]
            for t in range(11):
                rows.append(left+[X[x%b]-u for x,u in enumerate(rows[-1][:-b])])
            assert rows[4][6*b:]==list(X)*8
            halves.append(rows)
        for even,odd in product(halves,repeat=2):
            grid = [row for pair in zip(even,odd) for row in pair]
            y = 8
            last = max(x for x in range(6*b) if X[x%b] and
                       (not grid[y][x] or not grid[y+1][x]))
            E = tuple(i for i in range(2*b) if X[(last+1+i)%b])
            assert len(E)==b and b-1 in E
            bonus = tuple(t+2 for t in (0,1) if not grid[y+t][last])
            stats["arrays"] += 1
            stats[{(2,):"only_y2",(3,):"only_y3",(2,3):"both"}[bonus]] += 1
            for k in range(4):
                start = last+1+2*b*k
                assert all(grid[y+4*k+j][start+i] for i in E for j in (0,1))
                assert all(grid[y+4*k+j][start+b-1] for j in bonus)
            patterns.update((E,j) for j in bonus)
    assert patterns==set(product(positions(b),(2,3)))
    return stats


def power_digits(p,q,b,h,E,bonus,F,extra):
    # Ordinary order labels use the F positions, bonus choices use extra.
    m,n = p**(2*b),q**(2*h)
    assert p<q and p**(b-2)<q**h<p**b
    assert len(E)==b and bonus in E and len(F)==h and max(F)<extra<2*h
    ordinary = [e for e in E if e!=bonus]
    L = min(p**(b-1),q**h)
    code = []
    for u in range(L):
        px = sum((u//p**i%p)*p**e for i,e in enumerate(ordinary))
        qy = sum((u//q**i%q)*q**e for i,e in enumerate(F))
        for j in range(p):
            x,y = px+j*p**bonus,qy+j*q**extra
            z = x+m*((y-x)*pow(m,-1,n)%n)
            assert 0<=z<m*n and z%m==x and z%n==y
            code.append(z)
    assert len(set(code))==len(code)==p*L and len(code)**4>m*n
    return code


def power_verify(p,q,b,h,E,bonus,F,extra,words):
    D = p**(2*b)*q**(2*h)
    out = Counter()
    for x,y in combinations(words,2):
        n = abs(x-y)
        assert n
        if n%D==0:
            out["later_block"] += 1
        while n%D==0:
            n //= D
        u = v = 0
        while n%p==0:
            n //= p
            u += 1
        while n%q==0:
            n //= q
            v += 1
        assert u in E and (v in F or (u==bonus and v==extra))
        out["q_valuation_"+str(v)] += 1
        out["pairs"] += 1
    return out


def square_codes(p,b):
    primes = [q for q in range(p+1,p**(b//2)) if prime(q) and q*q>p**(b-2)]
    stats = Counter()
    for q,E,e in product(primes,positions(b),(2,3)):
        args = (p,q,b,2,E,b-1,(0,1),e)
        code = power_digits(*args)
        hits = power_verify(*args,code)
        assert hits["q_valuation_"+str(e)]==len(code)*(p-1)//2
        stats.update(hits)
        stats["codes"] += 1
    return dict(p=p,b=b,primes=primes,**stats)


def square_example(e):
    D,E = 2**8*3**4,(1,3,5,7)
    args = (2,3,4,2,E,3,(0,1),e)
    code = power_digits(*args)
    words = [x+D*y for x,y in product(code,repeat=2)]
    assert len(set(words))==256 and max(words)<D**2
    return dict(modulus=D,bonus_exponent=e,code=sorted(code),word_count=len(words),
                **power_verify(*args,words))


def slope_test():
    # Supplementary test with 3 chosen positions among 6, allowing gaps.
    b,h = 6,3
    stats = Counter()
    patterns = set()
    for X in activity(b):
        active = [x for x in range(2*b) if X[x%b]]
        for bits in product((0,1),repeat=h):
            rows = [i+h*v for i,v in enumerate(bits)]
            for values in product(active,repeat=h):
                last = {y+2*h*k:x+2*b*k for y,x in zip(rows,values) for k in range(3)}
                score = max(h*x-b*y for y,x in zip(rows,values))
                for center in (y+2*h for y in rows):
                    if h*last[center]-b*center!=score:
                        continue
                    low = center-h+1
                    F = tuple(y-low for y in range(low,center+h+1) if y in last)
                    M = max(last[low+i] for i in F)
                    assert len(F)==h and max(F)<2*h-1 and M<last[center]+b
                    E = tuple(i for i in range(2*b) if X[(M+1+i)%b])
                    bonus = last[center]+b-M-1
                    assert bonus in E
                    patterns.add((E,bonus,F))
                    stats["slope_maximizers"] += 1
                stats["assignments"] += 1
    for E,bonus,F in sorted(patterns):
        args = (2,3,b,h,E,bonus,F,2*h-1)
        code = power_digits(*args)
        stats.update(power_verify(*args,code))
        stats["codes"] += 1
    return stats


if __name__=="__main__":
    print(dumps(dict(transitions=[transitions(b) for b in (2,4,6)],
                     crt=[test_range(p,b) for p,b in
                          [(2,2),(3,2),(5,2),(7,2),(2,4),(3,4),(2,6),(2,8)]],
                     example_80=example(),
                     square_rows=square_rows(),
                     square_codes=[square_codes(p,b) for p,b in
                                   [(2,4),(3,4),(2,6),(2,8)]],
                     example_144=[square_example(e) for e in (2,3)],
                     cubic_slope=slope_test()),indent=2))
