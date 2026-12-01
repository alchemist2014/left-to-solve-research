"""Count eligible sequences with fixed observed win totals under a specified null."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import permutations, product


def count(eligible, wins, avoid_repeats):
    @lru_cache(None)
    def solve(left, last):
        if not any(left):
            return 1
        t = len(eligible)-sum(left)
        result = 0
        for i in eligible[t]:
            if left[i] and (not avoid_repeats or i!=last):
                rest = list(left)
                rest[i] -= 1
                result += solve(tuple(rest), i)
        return result
    return solve(tuple(wins), -1)


if __name__ == '__main__':
    schedules = ([(0,1,2)]*9, [(0,1),(1,2),(2,0)]*3)
    cycles = {order*3 for order in permutations(range(3))}
    for eligible in schedules:
        total = count(eligible,(3,3,3),False)
        no_repeat = count(eligible,(3,3,3),True)
        words = {word for word in product(*eligible) if Counter(word)=={0:3,1:3,2:3}}
        assert total == len(words)
        assert no_repeat == sum(all(a!=b for a,b in zip(word,word[1:])) for word in words)
        print(total, 'eligible sequences;', no_repeat,'without repeat;',len(words & cycles),'perfect rotations;',
              'rotation probability',Fraction(len(words & cycles),total))
