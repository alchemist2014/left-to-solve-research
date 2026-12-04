from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import json


def inspect(length):
    even = range(0,length,2)
    odd = range(1,length,2)
    marks = {4**i + 4**j for i in even for j in odd}
    counts = Counter(x+y for x,y in combinations_with_replacement(marks,2))
    assert all(n < 4**length for n in counts)
    hist = Counter(counts.values())
    e, o = len(even), len(odd)
    assert hist[1] == e*o*length//2 and hist[2] == comb(e,2)*comb(o,2)
    assert set(hist) <= {1,2}
    return {"base_four_digits":length,"marks":len(marks),"singleton_targets":hist[1],"double_targets":hist[2]}


if __name__ == "__main__":
    print(json.dumps([inspect(l) for l in range(1,25)],indent=2))
