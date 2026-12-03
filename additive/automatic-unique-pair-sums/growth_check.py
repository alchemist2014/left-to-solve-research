"""Count actual unordered pair sums, including diagonals, in three finite hosts."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import json

def multiplicities(values):
    pairs = Counter(a + b for a, b in combinations_with_replacement(sorted(values), 2))
    return Counter(pairs.values())

def check(base, size):
    p = [base**i for i in range(2*size)]
    powers = p[:size]
    grid = {p[2*i] + p[2*j+1] for i in range(size) for j in range(size)}
    triangle = {3*p[k] - p[j] for k in range(size) for j in range(k)}
    assert len(grid) == size**2 and len(triangle) == comb(size, 2)
    cases = []
    for host, values, single, double in [
        ('powers', powers, comb(size+1,2), 0),
        ('grid', grid, size**3, comb(size,2)**2),
        ('triangle', triangle, comb(size,4)+3*comb(size,3)+comb(size,2), comb(size,4))]:
        counts = multiplicities(values)
        assert sum(k*v for k,v in counts.items()) == comb(len(values)+1,2)
        assert set(counts) <= {1,2} and counts[1] == single and counts[2] == double
        cases.append(dict(host=host,marks=len(values),singletons=counts[1],doubles=counts[2]))
    return dict(base=base,size=size,cases=cases)

if __name__ == '__main__':
    print(json.dumps([check(base,size) for base in (9,16,31) for size in range(2,17)],indent=2))
