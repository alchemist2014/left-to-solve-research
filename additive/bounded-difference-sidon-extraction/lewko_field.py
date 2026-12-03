"""Check finite-field instances of the Lewko construction with exact integers."""
from collections import Counter
from itertools import combinations, product
import json


def check(k, prime, sampled=False):
    degree_count = k // 2
    positions = range(k-1)
    signs = [[(-1)**((r & (i+1)).bit_count()) for i in positions] for r in range(k)]
    fibers = []
    for j, poly in enumerate(product(range(prime), repeat=degree_count)):
        if sampled and j % 29:
            continue
        words = [sum(c*pow(i,e,prime) for e,c in enumerate(poly)) % prime for i in positions]
        symbols = [5**(i*prime + a) for i, a in enumerate(words)]
        fibers.append([sum(a*b for a,b in zip(row,symbols)) for row in signs])
    marks = [x for fiber in fibers for x in fiber]
    assert len(marks) == len(set(marks))
    differences = Counter(abs(y-x) for x,y in combinations(marks,2))
    assert max(differences.values()) <= 2
    intrafiber_sums = {x+y for fiber in fibers for x,y in combinations(fiber,2)}
    cap = (k*(k-1)//2)*prime**(degree_count-1)
    assert len(intrafiber_sums) <= cap
    if not sampled:
        assert len(intrafiber_sums) == cap
    if k == 4 and prime == 3:
        # Independent direct test of three separate digit blocks plus one singleton.
        positive = [x-min(marks)+1 for x in marks]
        base = 4*max(positive)+1
        union = [a*base**i for i in range(3) for a in positive] + [base**3]
        assert max(Counter(abs(y-x) for x,y in combinations(union,2)).values()) == 2
    return dict(k=k, q=prime, full=not sampled, fibers=len(fibers), marks=len(marks),
                integer_differences_tested=len(marks)*(len(marks)-1)//2,
                largest_positive_difference_multiplicity=max(differences.values()),
                intrafiber_sum_values=len(intrafiber_sums), upper_bound=cap)


specs = [(4,3,False),(4,5,False),(4,7,False),(4,11,False),(4,17,False),
         (8,7,True)]
print(json.dumps([check(*spec) for spec in specs], indent=2))
