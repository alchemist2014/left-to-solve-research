"""Search normalized perfect difference sets and every legal intermediate recut."""
from itertools import combinations
import json


def is_sidon(marks):
    distances = [b-a for a,b in combinations(sorted(marks),2)]
    return len(distances) == len(set(distances))


def main():
    output = []
    for n in range(2,7):
        v = n*(n-1)+1
        designs = cuts = trials = rigid = improved = 0
        for extra in combinations(range(2,v),n-2):
            parent = (0,1)+extra
            if len({(a-b)%v for a in parent for b in parent}) != v:
                continue
            designs += 1
            for a in parent:
                marks = sorted((x-a)%v for x in parent)
                D = marks[-1]
                g = v-D
                cuts += 1
                diffs = {b-c for c,b in combinations(marks,2)}
                assert all(j in diffs for j in range(1,g))
                for m in range(D+1,v):
                    rigid += 1
                    for b in marks:
                        sample = [(x-b)%m for x in marks]
                        if is_sidon(sample):
                            assert max(sample) >= D
                        trials += 1
                best_at_v = min(max((x-b)%v for x in marks) for b in marks)
                gaps = [b-c for c,b in zip(marks,marks[1:])] + [g]
                assert best_at_v == v-max(gaps)
                improved += best_at_v < D
        output.append(dict(order=n-1,modulus=v,normalized_designs=designs,
                           parent_cuts=cuts,intermediate_moduli=rigid,
                           intermediate_placements=trials,shorter_at_v=improved))
    print(json.dumps(output,indent=2))


if __name__ == '__main__':
    main()
