"""Check the exact unordered-count energy identity for all small cap-two fringes."""
from collections import Counter
from itertools import combinations_with_replacement
import json

def main():
    size = 13
    checked = 0
    for mask in range(1, 1 << size):
        marks = [i for i in range(size) if mask >> i & 1]
        sums = Counter(x+y for x,y in combinations_with_replacement(marks,2))
        if max(sums.values())>2:
            continue
        differences = Counter(x-y for x in marks for y in marks if x != y)
        diagonal = {2*x for x in marks}
        singles = sum(1 for v,n in sums.items() if n==1 and v not in diagonal)
        k = len(marks)
        assert sum(n*n for n in differences.values()) == 3*k*(k-1)-4*singles
        assert k*(k-1) <= 6*(marks[-1]-marks[0]) if k>1 else True
        checked += 1
    print(json.dumps(dict(ground_set_size=size,nonempty_cap_two_sets_checked=checked)))
if __name__=='__main__':
    main()
