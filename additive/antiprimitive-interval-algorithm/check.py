"""Compare the automaton to direct unions of exponent orbits over full small grids."""
import json
from random import Random
from pathlib import Path
from runpy import run_path

api = run_path(str(Path(__file__).with_name('automaton.py')))
bch_dimension, bose_distance, dimension = (api[k] for k in ('bch_dimension', 'bose_distance', 'dimension'))
orbit_count, leader_by_rank = (api[k] for k in ('orbit_count', 'leader_by_rank'))


def direct_grid(q, m, start):
    n = q**m + 1
    seen = set()
    dims = [None, n]
    for delta in range(2, n+1):
        point = (start + delta - 2) % n
        while point not in seen:
            seen.add(point)
            point = point * q % n
        dims.append(n - len(seen))
    return dims


def main():
    rng = Random(19121)
    full = []
    ranks_checked = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        m = 1
        while q**m <= 65:
            n = q**m + 1
            for start in range(n):
                expected = direct_grid(q, m, start)
                for delta in range(1, n+1):
                    assert bch_dimension(q, m, start, delta) == expected[delta], (q,m,start,delta)
                for delta in {2, (n+1)//2, n-1, n}:
                    stop = max(i for i in range(delta, n+1) if expected[i] == expected[delta])
                    assert bose_distance(q,m,start,delta) == stop
            full.append([q,m,n,n*n])
            dims = direct_grid(q,m,1)
            leaders = [i for i in range(1,n-1) if dims[i] > dims[i+1]]
            if (n-1)*q % n == n-1:
                leaders.append(n-1)
            assert [leader_by_rank(q,m,k+1) for k in range(len(leaders))] == leaders[::-1]
            assert orbit_count(q,m,[(0,0)]) == len(leaders)
            ranks_checked += len(leaders)
            m += 1
    intervals_tested = 0
    for q,m in ((2,9), (2,12), (3,7), (5,5), (8,4), (17,3), (31,2)):
        n = q**m+1
        for _ in range(30):
            intervals = []
            removed = set()
            for _ in range(rng.randrange(1,5)):
                a = rng.randrange(n)
                b = min(n-1, a+rng.randrange(1,n//8+2))
                intervals.append((a,b))
                for x in range(a,b+1):
                    while x not in removed:
                        removed.add(x)
                        x=x*q%n
            assert dimension(q,m,intervals) == n-len(removed),(q,m,intervals)
            expected_orbits = 0
            for x in range(n):
                if x not in removed:
                    expected_orbits += 1
                    while x not in removed:
                        removed.add(x)
                        x=x*q%n
            assert orbit_count(q,m,intervals) == expected_orbits
            intervals_tested += 1
    demonstrations = []
    for q,m in ((2,64),(3,40),(2**31,8)):
        n = q**m + 1
        digit = (n//7 + n//193) % n
        delta = n//71 + 1
        k = bch_dimension(q,m,digit,delta)
        demonstrations.append(dict(q=q,m=m,length=str(n),start=str(digit),distance=str(delta),dimension=str(k)))
    print(json.dumps(dict(full_parameter_grids=full,all_start_distance_pairs=sum(r[3] for r in full),
                          exact_rank_queries=ranks_checked,
                          random_interval_unions=intervals_tested,demos=demonstrations),indent=2))


if __name__ == "__main__":
    main()
