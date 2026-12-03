"""Exact row-cover checks on finite Singer and Bose--Chowla parents.

Field elements in the arithmetic helper are primitive-element log indices:
-1 is field zero; this program uses None for projective infinity.
"""
from collections import Counter
from itertools import product
from math import gcd
import json
from toric_field import Field


def get_line(f, q, family):
    period = f.period
    if family == "bose":
        v = period
        shift = -f.sub(1, q) % period
        marks = sorted(f.add(1, t) for t in [-1, *range(0, period, period // (q-1))])
        coordinate = {s: (s + shift) % period for s in marks}
        points = [*coordinate.values(), None]
        def coefficients(delta, L):
            first = -((L + 1) * shift + delta) % period
            return first, q * first % period
    else:
        v = q*q + q + 1
        marks = [s for s in range(v)
                 if f.add(f.add(s, q*s % period), q*q*s % period) == -1]
        coordinate = {s: f.neg((s - q*q*s) % period) for s in marks}
        points = list(coordinate.values())
        def coefficients(delta, L):
            sign = (L + 1) * f.minus
            return ((q*q - 1)*delta - sign) % period, ((q*q - q)*delta - sign) % period
    assert len(set(points)) == q + 1
    return v, marks, coordinate, points, coefficients


def coprime_polynomials(f, a, b):
    def strip(poly):
        while poly and poly[-1] == -1:
            poly.pop()
        return poly
    a, b = strip(list(a)), strip(list(b))
    while b:
        while a and len(a) >= len(b):
            multiple = (a[-1] - b[-1]) % f.period
            offset = len(a) - len(b)
            for i, coefficient in enumerate(b):
                a[offset + i] = f.sub(a[offset + i], f.mul(multiple, coefficient))
            strip(a)
        a, b = b, a
    return len(a) == 1


def check_family(p, e, family, L):
    q = p**e
    f = Field(p, e*(2 if family == "bose" else 3))
    v, marks, coordinate, points, coefficients = get_line(f, q, family)
    mark_set = set(marks)
    counts = Counter()
    min_max = []
    one, zero = 0, -1
    two = f.add(one, one)
    for a, b in product(sorted({1, v-1, next((u for u in range(2,v) if gcd(u,v)==1),1)}),
                        sorted({0,1,v//2})):
        delta = -(L+1)*b*pow(a,-1,v) % v
        A, B = coefficients(delta, L)
        phys = [1+(a*s+b-1)%v for s in marks]
        edges = set()
        for ids in product(range(len(marks)),repeat=3):
            i,j,k = ids
            total = L*phys[i]+phys[j]+phys[k]
            if total in phys and len(set([*ids,phys.index(total)]))==4:
                edges.add(sum(1<<h for h in [*ids,phys.index(total)]))
        best = max(mask.bit_count() for mask in range(1<<len(marks))
                   if all(mask & edge != edge for edge in edges))
        min_max.append(best)
        rows = []
        for s in marks:
            x = coordinate[s]
            U, V = f.mul(A,f.power(x,L)), f.mul(B,f.power(f.comp(x),L))
            UplusV = f.add(U,V)
            if U==one or V==one or UplusV==zero or f.mul(U,V)==UplusV:
                continue
            c = f.comp(-V % f.period)
            d = (UplusV - U - V) % f.period
            branch = ([c, d] if p==2 else
                      [f.mul(c,c), f.sub(f.mul(two, f.mul(c,d)),
                                         f.mul(f.mul(two,two), -U % f.period)), f.mul(d,d)])
            row = Counter()
            for y in points:
                if y is None:
                    t = None
                else:
                    numerator = f.mul(f.mul(U,y),f.add(f.comp(V),f.mul(V,y)))
                    denominator = f.sub(f.mul(UplusV,y),V)
                    assert not (numerator==zero and denominator==zero)
                    if denominator==zero:
                        t=None
                    elif numerator==zero:
                        t=zero
                    else:
                        t=(numerator-denominator)%f.period
                assert t in points
                row[t]+=1
            assert max(row.values())<=2
            brutecount = Counter()
            for y,z in product(marks,repeat=2):
                w=(L*s+y+z-delta)%v
                if w in mark_set:
                    brutecount[coordinate[w]]+=1
            for w in coordinate.values():
                assert row[w]==brutecount[w]
                counts["physical_row_coefficients"]+=1
            rows.append((row,branch))
        for i,(row,branch) in enumerate(rows):
            for other,branch2 in rows[:i]:
                if not coprime_polynomials(f,branch,branch2):
                    counts["branch_intersections"]+=1
                    continue
                rational_points = sum(row[t]*other[t] for t in points)
                assert (rational_points-(q+1))**2<=4*q
                counts["disjoint_branch_hasse_certificates"]+=1
        counts["affine_images"]+=1
    return dict(family=family,q=q,L=L,marks=len(marks),
                distinct_only_maximum_range=[min(min_max),max(min_max)], **counts)


if __name__=="__main__":
    rows=[check_family(p,e,fam,L) for L in (1,2,3,4,5) for fam in ("singer","bose")
          for p,e in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1)]]
    print(json.dumps(rows,indent=2))
