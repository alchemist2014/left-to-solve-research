"""Cross-check harmonic maxima and ties by joining two lists of 3-AP-free sets."""
from fractions import Fraction
from math import lcm
from pathlib import Path
import json


def optimum(n):
    split = n // 2
    denominator = lcm(*range(1, n + 1))
    weights = [denominator // (i + 1) for i in range(n)]
    def bit(i):
        return 1 << i
    left = bit(split) - 1
    triples = [bit(i) | bit(i + d) | bit(i + 2*d)
               for d in range(1, (n+1)//2) for i in range(n - 2*d)]
    halves = []
    for interval in (range(split), range(split, n)):
        options = [(0, 0)]
        for i in interval:
            forbidden = [t ^ bit(i) for t in triples if t.bit_length() == i+1]
            options += [(s | bit(i), w + weights[i]) for s,w in options
                        if all(s & f != f for f in forbidden)]
        halves.append(sorted(options, key=lambda p: -p[1]))
    first, second = halves
    crosses = [(t & left, t & ~left) for t in triples if t & left and t & ~left]
    all_right = bit(len(second))-1
    incompatible = {}
    for _, required in crosses:
        if required not in incompatible:
            incompatible[required] = sum(bit(i) for i,(s,_) in enumerate(second)
                                         if s & required == required)
    best, winners = -1, []
    for a, wa in first:
        if wa + second[0][1] < best:
            break
        valid = all_right
        for required, forbidden in crosses:
            if a & required == required:
                valid &= ~incompatible[forbidden]
        while valid:
            choice = valid & -valid
            b, wb = second[choice.bit_length()-1]
            score = wa + wb
            if score < best:
                break
            if score > best:
                best, winners = score, []
            winners.append([i+1 for i in range(n) if (a|b) & bit(i)])
            valid ^= choice
    return str(Fraction(best, denominator)), sorted(winners)


if __name__ == '__main__':
    path = Path(__file__).with_name('results.json')
    for row in json.loads(path.read_text())['harmonic']:
        value, sets = optimum(row['n'])
        assert value == row['optimum'] and sets == row['winners'], row['n']
    print('All 40 exact maxima and full tie sets reproduced by the two-half join.')
