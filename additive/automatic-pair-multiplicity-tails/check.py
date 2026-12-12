"""Independent integer enumeration and signed-column counts for the sharp family."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def indicator(n, base, rank):
    weight = 0
    while n:
        n, r = divmod(n, base)
        if r == base - 1:
            n += 1
        elif r not in (0,1):
            return False
        weight += r != 0
    return weight <= rank


def representations(n, base, rank):
    """Column DP. The sign/order comparisons use the highest nonzero digit."""
    digits = []
    while n:
        n, digit = divmod(n,base)
        digits.append(digit)
    digits.append(0)  # A positive mark <= target has highest index <= target length.

    @lru_cache(None)
    def count(pos, carry, used_x, used_y, sign_x, sign_y, order):
        if pos == len(digits):
            return int(carry == 0 and sign_x >= 0 and sign_y >= 0 and order <= 0)
        total = 0
        for a,b in product((-1,0,1), repeat=2):
            x,y = used_x+(a!=0),used_y+(b!=0)
            if x > rank or y > rank:
                continue
            c,rem = divmod(a+b+carry-digits[pos],base)
            if rem == 0:
                comp = (a > b)-(a < b) if a != b else order
                total += count(pos+1,c,x,y,a or sign_x,b or sign_y,comp)
        return total

    return count(0,0,0,0,0,0,0)


def compare_integers():
    rows = []
    limit = 700
    for base in (5,7):
        for rank in range(1,5):
            marks = [n for n in range(limit) if indicator(n,base,rank)]
            actual = Counter(x+y for x,y in combinations_with_replacement(marks,2) if x+y < limit)
            assert all(representations(n,base,rank) == actual[n] for n in range(limit))
            rows.append({"base":base,"rank":rank,"targets":limit,"marks":len(marks),
                         "maximum":max(actual.values())})
    return rows


def sharp_targets():
    rows = []
    base = 5
    for rank in range(2,6):
        for j in range(1,rank):
            q = rank-j
            low_count = 7
            high = [base**i for i in range(low_count,low_count+2*q+2)]
            low = [base**i for i in range(low_count)]
            min_count = None
            max_count = 0
            total = 0
            for visible in combinations(high,2*q):
                target = sum(visible)
                first,second = sum(visible[:q]),sum(visible[q:])
                pairs = set()
                for invisible in combinations(low,j):
                    s = sum(invisible)
                    a,b = first+s,second-s
                    assert a+b==target and a>0 and b>0
                    assert indicator(a,base,rank) and indicator(b,base,rank)
                    pairs.add(tuple(sorted((a,b))))
                assert len(pairs) == comb(low_count,j)
                actual = representations(target,base,rank)
                assert actual >= len(pairs)
                min_count = actual if min_count is None else min(min_count,actual)
                max_count = max(max_count,actual)
                total += 1
            rows.append({"rank":rank,"j":j,"targets":total,"constructed_pairs_per_target":comb(low_count,j),
                         "true_multiplicity_range":[min_count,max_count]})
    return rows


if __name__ == "__main__":
    print(json.dumps({"integer_crosscheck":compare_integers(),"sharp_family_exact_counts":sharp_targets()},indent=2))
