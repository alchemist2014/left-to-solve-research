"""Exact checks using count-law vertices and exhaustive ordered band patterns."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def vertices(n, p):
    # Barycentric coefficients of the moment point on a count-support triangle.
    mean = n * p
    second = mean + n * (n - 1) * p**2
    for i, j, k in combinations(range(n + 1), 3):
        points = (i, j, k)
        weights = []
        for a, b, c in ((i, j, k), (j, i, k), (k, i, j)):
            weights.append((second - (b + c) * mean + b*c) / ((a-b)*(a-c)))
        if min(weights) >= 0:
            yield sum(w / x for x, w in zip(points, weights) if x)


def predicted(n, p):
    t = 1 + (n - 1) * p
    j = int(t)
    return n*p*((j + 1 - t)/j**2 + (t-j)/(j+1)**2)


def iid(n, p):
    return sum(F(comb(n,k), k) * p**k * (1-p)**(n-k) for k in range(1,n+1))


def raw_max(n, p):
    low = p**2 / 4
    return sum(F(comb(n,k), k)*(p**k-low**k)*(1-p)**(n-k) for k in range(1,n+1)) + low**n/n


def raw_direct(n, p):
    probs = (p**2/4, 1-p, p-p**2/4)
    total = F(0)
    for word in product(range(3), repeat=n):
        first = next((i for i in word if i != 1), None)
        if first == max(word):
            weight = F(1, word.count(first))
            for i in word:
                weight *= probs[i]
            total += weight
    return total


def main():
    cases = 0
    for n in range(2,15):
        ps = {F(i,24) for i in range(25)} | {F(2,3*(n-1))} | {F(j,n-1) for j in range(n)}
        for p in ps:
            result = min(vertices(n,p))
            assert result == predicted(n,p)
            assert result <= F(n,3*(n-1))
            if p == F(2,3*(n-1)):
                assert result == F(n,3*(n-1))
            cases += 1
    bands = 0
    for n in range(1,7):
        for p in (F(0),F(1,5),F(1,2),F(3,4),F(1)):
            assert raw_direct(n,p) == raw_max(n,p)
            # Directly condition on which time the selected best score arrives.
            q = 1-p
            from_arrivals = sum(q**i * (1-q**(n-i))/(n-i) for i in range(n))
            assert from_arrivals == iid(n,p)
            bands += 3**n
    n = 20
    left, right = F(0), F(1)
    for _ in range(55):
        p = (left + right)/2
        odds = p/(1-p)
        slope = 1-sum(F(comb(n-1,k),k*(k+1))*odds**k for k in range(1,n))
        if slope > 0:
            left = p
        else:
            right = p
    rank = F(7,20)*sum(F(1,k) for k in range(7,20))
    print(cases,'moment programs;',bands,'ordered band patterns')
    print('n=20: IID cutoff exceedance, IID success, worst success at same cutoff')
    print(*(float(x) for x in (p,iid(n,p),predicted(n,p))))
    print('robust optimal success', F(20,57), 'rank success',float(rank))


if __name__ == '__main__':
    main()
