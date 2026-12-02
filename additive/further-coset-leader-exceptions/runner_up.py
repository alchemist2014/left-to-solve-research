"""Determine the second off-pattern leader by complete finite gap enumeration."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import json


def even_compositions(total):
    if total == 0:
        yield ()
    for part in range(2, total + 1, 2):
        for rest in even_compositions(total - part):
            yield (part,) + rest


def compare_shapes(h, slack):
    d = 3*h + 2 + slack
    best = {}
    # If slack is zero the top layer has only one exceptional orbit.
    base = h-2 if slack == 0 else h
    excess = d-3*base
    for shifts in product(range(0, excess, 2), repeat=3):
        odds = tuple(base+shift for shift in shifts)
        remainder = d-sum(odds)
        if remainder < 2:
            continue
        for evens in even_compositions(remainder):
            if len(evens)%2 == 0:
                continue
            # Fix cyclic orientation at the first long gap. The other
            # two long gaps occupy any later pair of positions.
            length = 3 + len(evens)
            for first, second in combinations(range(1,length),2):
                rest = iter(evens)
                gaps = tuple(odds[0] if i==0 else odds[1] if i==first
                             else odds[2] if i==second else next(rest)
                             for i in range(length))
                eq = min(gaps[i:]+gaps[:i] for i in range(length))
                if eq in best:
                    continue
                marks = set()
                pos = 0
                for g in gaps:
                    marks.add(pos)
                    pos += g
                word = []
                bit = 0
                for i in range(2*d):
                    word.append(str(bit))
                    bit ^= i%d not in marks
                digits = ''.join(word)
                least, start = min(((digits+digits)[i:i+d],i) for i in range(2*d))
                assert start%d in marks
                k = sorted(marks).index(start%d)
                ordered = gaps[k:]+gaps[:k]
                b = (2**d-2)//6
                best[eq] = (b-int(least,2)-1,ordered)
    return sorted(best.values())


def quadratic(rows):
    points = [(Fraction(2**h),Fraction(value)) for h, value in rows]
    first, middle, last = points
    def slope(a,b):
        return (b[1]-a[1])/(b[0]-a[0])
    a = (slope(middle,last)-slope(first,middle))/(last[0]-first[0])
    b = slope(first,middle) - a*(first[0]+middle[0])
    c = first[1]-a*first[0]**2-b*first[0]
    return a,b,c


def main():
    p=Path(__file__).with_name('automaton.py')
    orbit_count=run_path(str(p))['orbit_count']
    output = []
    for slack in (0,2,4):
        rows = []
        representatives=[]
        min_h = 11 if slack == 0 else 7
        for h in range(min_h,min_h+6,2):
            candidates=compare_shapes(h,slack)
            offset,shape = candidates[1]
            rows.append((h,offset))
            representatives.append(list(shape))
        coefficients=quadratic(rows)
        checks=[]
        for h in range(1,30,2):
            if h == 1 and slack == 0:
                continue
            d = 3*h+2+slack
            u=2**h
            value=coefficients[0]*u*u+coefficients[1]*u+coefficients[2]
            assert value.denominator==1
            value=int(value)
            b=(2**d-2)//6
            counts=[]
            for offset in [value-1,value]:
                nd=offset//2
                # Count all digit-selected offsets up to this point, including zero.
                digits=[]
                while nd:
                    nd,r=divmod(nd,4)
                    digits.append(r)
                masks=0
                for i in reversed(range(len(digits))):
                    if digits[i]>=1:
                        masks+=1<<i
                    if digits[i]>1:
                        masks+=1<<i
                        break
                else:
                    masks+=1
                counts.append(orbit_count(2,d,[(0,b-offset-1)])-1-masks)
            assert counts==[1,2], (d,value,counts)
            checks.append([d,value,*counts])
        output.append(dict(slack=slack,shapes=representatives,coefficients=list(map(str,coefficients)),independent_boundary_counts=checks))
    print(json.dumps(output,indent=2))


if __name__=='__main__':
    main()
