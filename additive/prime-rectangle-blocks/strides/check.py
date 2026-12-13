"""Exact finite checks of strided rectangle inversion. Python 3.9+."""
from collections import Counter
from itertools import product
from json import dumps


def line_inverse(f,a,r):
    # Invert sum_{k<r} g(i+ak) = f(i) with zero left continuation.
    d,P = a*(r-1),a*r
    return [0]*d + [sum(f[i-d::-P]) - (sum(f[i-P::-P]) if i>=P else 0)
                    for i in range(d,len(f))]


def separate(M,a,b,r,s):
    rows = [line_inverse(row,b,s) for row in M]
    cols = [line_inverse(col,a,r) for col in zip(*rows)]
    return [list(row) for row in zip(*cols)]


def corner(M,a,b,r,s):
    # Independently solve each equation for its last corner.
    n,m = len(M),len(M[0])
    g = [[0]*m for _ in range(n)]
    offsets = [(a*k,b*l) for k,l in product(range(r),range(s)) if k or l]
    A,B = a*(r-1),b*(s-1)
    for i in range(A,n):
        for j in range(B,m):
            g[i][j] = M[i-A][j-B] - sum(g[i-x][j-y] for x,y in offsets)
    return g


def marginal(g,h,k,b,s):
    # Array coordinates start at (-h,-k). Sum along each row for all
    # complete windows starting at a nonnegative column.
    X = []
    for row in g:
        u = sum(row[k:k+b*s:b])
        assert all(sum(row[j:j+b*s:b]) == u for j in range(k,len(row)-b*(s-1)))
        X.append(u)
    return X[h:]


def classify(g,h,k,a,b,r,s):
    X = marginal(g,h,k,b,s)
    Y = marginal(list(zip(*g)),k,h,a,r)
    for Z,t,u in ((X,a,r),(Y,b,s)):
        assert len(Z) == 2*t*u and set(Z) == {0,1}
        assert Z[:t*u] == Z[t*u:]
        assert all(sum(Z[i:i+t*u:t]) == 1 for i in range(t*u+1))
    assert all(row[k:] == [x*y for y in Y] for x,row in zip(X,g[h:]))
    return any(any(row) for row in g[:h]) or any(any(row[:k]) for row in g)


def tables(shapes,maximum):
    stats = Counter()
    for a,b,r,s in shapes:
        stats["shapes"] += 1
        I = [max(0,-i) for i in range(-2,2*a*r)]
        J = [max(0,-j) for j in range(-2,2*b*s)]
        for tail in product(range(maximum+1),repeat=8):
            profile = (1,)+tail
            M = [[profile[3*u+v] for v in J] for u in I]
            g = separate(M,a,b,r,s)
            assert g == corner(M,a,b,r,s)
            stats["tables"] += 1
            stats["compared_entries"] += len(I)*len(J)
            if min(map(min,g)) >= 0:
                stats["nonnegative"] += 1
                stats["nonzero_negative_strip"] += classify(g,2,2,a,b,r,s)
    return stats


def choices(amax,rmax):
    for a in range(1,amax+1):
        for r in range(2,rmax+1):
            for offsets in product(range(r),repeat=a):
                yield a,r,sorted(i+a*j for i,j in enumerate(offsets))


def long_gap(a,r):
    return a,r,list(range(a))


def test_gaps():
    stats = Counter()
    for a,r,x in [*choices(6,5),long_gap(13,2),long_gap(17,2),
                  long_gap(13,3),long_gap(17,5)]:
        stats["selections"] += 1
        z = [u+t*a*r for t in range(3) for u in x]
        maximum = max(z[i+1]-z[i] for i in range(a))
        assert maximum <= a*(r-1)+1
        stats["gap_exceeds_average"] += maximum > r
        stats["largest_gap"] = max(stats["largest_gap"], maximum)
        for i in range(a):
            for length in range(2*a+1):
                j = length%a
                err = z[i+length]-z[i]-length*r
                if j == 0:
                    assert err == 0
                else:
                    assert -j*(r-1) <= err <= (a-j)*(r-1)
                assert abs(err) <= (a-1)*(r-1)
                stats["partial_sums"] += 1
                stats["positive_extremum"] += err == (a-1)*(r-1) and err > 0
    return stats


def axis(a,r,selected):
    # Choose the positive-axis pattern and extend it by zero to the left.
    h = a*(r-1)
    g = [int(i>=0 and i%(a*r) in selected) for i in range(-h,3*a*r)]
    M = [sum(g[i:i+a*r:a]) for i in range(h+2*a*r)]
    assert all(v == 1 for v in M[h:])
    return g[:len(M)],M


def realize():
    stats = Counter()
    pairs = list(product(choices(3,3),repeat=2))
    pairs.extend([(long_gap(13,2),long_gap(17,2)),(long_gap(13,3),long_gap(17,5))])
    for (a,r,x),(b,s,y) in pairs:
        X,U = axis(a,r,x)
        Y,V = axis(b,s,y)
        M = [[u*v for v in V] for u in U]
        g = [[u*v for v in Y] for u in X]
        assert separate(M,a,b,r,s) == corner(M,a,b,r,s) == g
        assert not classify(g,a*(r-1),b*(s-1),a,b,r,s)
        stats["pairs"] += 1
        # For 2 and 3 the two nominal mass multipliers can be 3/2 and 2.
        # Check exponent 8/(7rs) at each pair of move counts through two
        # cycles, with a constant for the discrepancy of cumulative gaps.
        for u in range(2*a+1):
            dx = x[u%a]-x[0]+(u//a)*a*r
            for v in range(2*b+1):
                dy = y[v%b]-y[0]+(v//b)*b*s
                bound = (3**u*2**v)**(7*r*s)
                demand = (2**dx*3**dy)**8 * 2**(7*r*s*u)
                loss = (2**((a-1)*(r-1))*3**((b-1)*(s-1)))**8
                assert bound*loss >= demand
                stats["move_count_pairs"] += 1
                stats["unit_constant_fails"] += bound < demand
    return stats


def controls():
    # A full-plane example with flat windows but no cutoff. Truncating
    # both axes keeps flatness in the quadrant and loses it on a strip.
    def z(i,j):
        return int(i%2 == 0 and (j-i//2)%2 == 0)
    def total(i,j,cut):
        return sum(z(k,l) for k in (i,i+1) for l in (j,j+1)
                   if not cut or min(k,l)>=0)
    assert all(total(i,j,False)==1 for i,j in product(range(-4,5),repeat=2))
    assert all(total(i,j,True)==1 for i,j in product(range(5),repeat=2))
    assert total(0,-1,True) != total(2,-1,True)
    assert z(0,0)*z(2,1) != z(0,1)*z(2,0)


if __name__ == "__main__":
    controls()
    old = tables(((1,1,r,s) for r,s in product(range(2,6),repeat=2)),1)
    assert old["tables"] == 4096 and old["nonnegative"] == 194
    shapes = ((a,b,r,s) for a,b in product(range(1,4),repeat=2) if (a,b)!=(1,1)
              for r,s in product(range(2,5),repeat=2))
    print(dumps(dict(unit_stride=old, strided=tables(shapes,1),
                     ternary=tables([(2,3,2,2)],2), gaps=test_gaps(),
                     realized=realize()),indent=2))
