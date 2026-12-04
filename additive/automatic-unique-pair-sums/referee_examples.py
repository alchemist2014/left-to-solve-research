"""Direct exact representation counts in two separated automatic examples."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def frequencies(marks):
    sums = Counter(a+b for a,b in combinations_with_replacement(sorted(marks), 2))
    return dict(sorted(Counter(sums.values()).items()))


def run():
    result = []
    for b in (2, 3, 5):
        B = b**3
        for n in range(2, 14):
            powers = [B**i for i in range(2*n)]
            triangular = frequencies({a+c for a,c in combinations(powers[:n], 2)})
            rectangular = frequencies({a+c for a,c in product(powers[::2],powers[1::2])})
            tri_exact = {1:comb(n,2)+3*comb(n,3)}
            if n>=4:
                tri_exact[3]=comb(n,4)
            rect_exact = {1:n*n+2*n*comb(n,2), 2:comb(n,2)**2}
            assert triangular==tri_exact and rectangular==rect_exact
            result.append([b,n,triangular,rectangular])
    return result


if __name__=="__main__":
    print(json.dumps(run(), indent=1))
