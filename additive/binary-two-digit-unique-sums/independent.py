"""Exhaust the transition certificates against direct integer pair sums."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

def check(width=7):
    stats = Counter()
    power = [1 << j for j in range(width)]
    triples = list(combinations(range(width), 3))
    for types in product(range(4), repeat=width):
        edges = [a+b for a,b,s,t in ((power[i],power[j],types[i],types[j])
                                      for i,j in combinations(range(width),2))
                 if s and t and s != t]
        # Taking every possible unary mark and 0 is the largest support for this graph.
        marks = [0]+power+edges
        count = Counter(a+b for a,b in combinations_with_replacement(marks, 2))
        for i,j,k in triples:
            indices = (i,j,k)
            labels = tuple(types[t] for t in indices)
            if labels[0] and labels.count(labels[0]) == 3:
                expected = sum(t > 0 and types[t-1] not in (0,labels[0]) for t in indices)
                assert count[sum(power[t] for t in indices)] == expected
                stats['homogeneous_triples'] += 1
            if labels.count(0) == 1:
                spot = indices[labels.index(0)]
                remaining = [t for t in labels if t]
                if spot and remaining[0] == remaining[1] and types[spot-1] not in (0,remaining[0]):
                    assert count[sum(power[t] for t in indices)] == 1
                    stats['switch_certificates'] += 1
        stats['type_assignments'] += 1
    return dict(stats)


def alternating_example(limit=65535):
    marks = [0] + [2**i + 2**j for i in range(limit.bit_length())
                   for j in range(i+1,limit.bit_length())
                   if (i-j) % 2 and 2**i + 2**j <= limit]
    values = Counter(a+b for a,b in combinations_with_replacement(marks, 2) if a+b <= limit)
    for target in range(1, limit+1):
        positions = [t for t in range(target.bit_length()) if target >> t & 1]
        if len(positions) == 4:
            predicted = 2 * (sum(t % 2 for t in positions) == 2)
        elif len(positions) == 3:
            predicted = sum(t > 0 for t in positions) if len({t%2 for t in positions}) == 1 else 0
        elif len(positions) == 2:
            i,j = positions
            predicted = ((1 + (i > 0) + (i > 1) + (j > 1) - (i > 0 and j == i+1)) if (i-j)%2 else 0)
        else:
            predicted = 0
        assert values[target] == predicted, (target, values[target], predicted)
    assert values[0] == 1 and sorted(t for t,r in values.items() if r==1) == [0,3]
    assert max(values.values()) == values[36] == 4
    return {'through':limit,'marks':len(marks),'histogram':dict(sorted(Counter(values[t] for t in range(limit+1)).items()))}

if __name__ == '__main__':
    print(json.dumps({'typed_graph':check(),'cross_parity':alternating_example()},indent=2,sort_keys=True))
