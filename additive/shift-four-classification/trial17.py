"""Check the exact physical radius of the explicit shift-four trial unit."""
from math import gcd
import json


def inspect(n):
    P = 1 << n
    N = P + 4
    u = N // 6 + 17
    assert gcd(N, u) == 1
    A = [(1 << j) for j in range(n-2)] + [N//4, N//2-1]
    values = [min(x*u % N, -x*u % N) for x in A]
    winner = max(values)
    assert 192*winner == 77*N + 204 and 32*winner < 13*N
    assert values.index(winner) == n-6 and values.count(winner) == 1
    return dict(rank=n, radius=winner)


if __name__ == '__main__':
    checks = [inspect(n) for n in range(9, 1010, 6)]
    print(json.dumps(dict(ranks_checked=len(checks), first=checks[:5],
                          last_rank=checks[-1]['rank']), indent=2))
