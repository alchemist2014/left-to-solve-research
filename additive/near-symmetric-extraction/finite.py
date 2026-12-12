"""Direct finite comparison at the first perturbation boundary."""
from collections import Counter
from itertools import combinations, combinations_with_replacement as pairs
from json import dumps


def check(n):
    sets = 0
    eligible = Counter()
    failed = Counter()
    first = {}
    for bits in range(1 << n):
        A = [0] + [i+1 for i in range(n) if bits >> i & 1]
        sets += 1
        b0 = max(Counter(y-x for x,y in combinations(A, 2)).values(), default=0)
        sums = Counter(x+y for x,y in pairs(A, 2))
        for s,r in sums.items():
            if r < 1:
                continue
            F = [x for x in A if s-x in A]
            k = len(A)-len(F)
            if k == 0:
                continue
            for g in range(max(1,(b0+k)//2),r+1):
                b = 2*g+1-k
                assert b >= b0
                m = r-g
                label = ('one' if k == 1 else 'many') + '/' + str(m)
                eligible[label] += 1
                # An optimum of size |A|−m must omit m core marks.
                for omit in combinations(F, m):
                    B = [x for x in A if x not in omit]
                    if max(Counter(x+y for x,y in pairs(B,2)).values())<=g:
                        break
                else:
                    assert m == 0 or (m == 1 and 1 < k <= b)
                    failed[label] += 1
                    first.setdefault(label, (A,s,b,k,g))
    return dict(max_span=n, sets=sets, eligible=eligible, failures=failed, first_failures=first)


if __name__ == '__main__':
    print(dumps(check(21), indent=2, sort_keys=True))
