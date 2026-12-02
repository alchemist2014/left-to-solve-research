"""Compare the three canonical gap-list evaluations with their polynomials.

Generate the bits from positions of marks, advancing the bit only at nonmarks.
A completely separate orbit-count checker is linked from the audit report.
"""
from itertools import combinations_with_replacement, permutations
import json


def least_word(gaps):
    d = sum(gaps)
    marks = {sum(gaps[:j]) for j in range(len(gaps))}
    bit = 0
    bits = []
    for i in range(2*d):
        bits.append(str(bit))
        bit ^= i%d not in marks
    assert bit == 0
    word = ''.join(bits)
    return min(word[i:]+word[:i] for i in range(2*d))[:d]


def shapes(h,slack):
    length = 3*h+2+slack
    allowed = [2,4,6,h,h+2,h+4]
    ring = set()
    for count in (4,6):
        for multiset in combinations_with_replacement(allowed,count):
            if sum(multiset) != length or sum(x%2 for x in multiset) != 3 or h not in multiset:
                continue
            for g in set(permutations(multiset)):
                ring.add(min(g[i:]+g[:i] for i in range(count)))
    return ring


def main():
    rows = []
    for h in (7,9,11,13,15,17):
        u = 1<<h
        for slack in (0,2,4):
            d = 3*h+2+slack
            candidates = shapes(h,slack)
            ranked = sorted(((least_word(g),g) for g in candidates), reverse=True)
            assert len(ranked) == {0:1,2:4,4:14}[slack]
            champion = int(ranked[0][0],2)+1
            b = ((1<<d)-2)//6
            expected = {0:2*u*(u+1)//3,2:2*u*(4*u+1)//3,4:8*u*u-2*u}[slack]
            assert b-champion == expected
            rows.append(dict(h=h,slack=slack,orders=len(ranked),first_exception=expected))
    print(json.dumps(rows,indent=2))


if __name__ == '__main__':
    main()
