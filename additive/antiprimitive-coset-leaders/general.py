"""Independent all-rank gap validation against a direct modular orbit census."""
from independent import leaders
from math import prod
import json


def top_values(q, m):
    h = m & -m
    k = h.bit_length() - 1
    d = m // h
    if m in (2, 4):
        maximum = q*(q-1)//2 if m == 2 else q*(q-1)*(q*q-1)//2
        if m == 2:
            return [maximum, maximum-(q-1),maximum-q]
        return [maximum,maximum-q,maximum-(q-1)*(q*q-1)]
    P = lambda j: prod(q**(2**i)-1 for i in range(j))
    maximum = (q * P(k) * (q**m + 1)) // (2*(q**h+1))
    if d == 1:
        return [maximum, maximum-q*P(k-2),maximum-q**(h//4+1)*P(k-3)]
    first_gap, rem = divmod(P(k)*(q**(m-h)+q**h),q**(h-1)*(q**h+1))
    assert rem == 0
    second = maximum-first_gap
    second_gap = q*P(k+1) if d >= 5 else q**(h//2+1)*P(k)
    return [maximum,second,second-second_gap]


if __name__ == '__main__':
    records = []
    for q, ranks in ((2,range(6,25,2)),(4,range(2,13,2)),
                     (8,range(2,9,2)),(16,range(2,7,2))):
        for m in ranks:
            expected = top_values(q,m)
            found, count = leaders(q,m)
            assert expected == found, (q,m,expected,found)
            records.append(dict(q=q,m=m,positive_orbits=count,top_three=found))
    print(json.dumps(dict(total_residues=sum(row['q']**row['m'] for row in records),
                          rows=records),indent=2))
