"""Replay the exact prescribed-size construction with integer arithmetic."""
import json
from math import isqrt


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def check(n, tolerance):
    step = min(tolerance, n * n)
    k = isqrt((4 * n * n - 1) // step) + 1
    diameter = step * k * k
    m = n - 4 * k
    assert m > 0 and 4 * n * n <= diameter <= 9 * n * n
    p = next(q for q in range(n, 2 * n) if prime(q))
    core = {2 * p * i + i * i % p for i in range(m)}
    fence = {step * i for i in range(k)} | {step * k * j for j in range(1, k+1)}
    marks = core | fence | {diameter - x for x in fence}
    assert len(marks) <= n
    for x in range(n):
        if len(marks) == n:
            break
        marks.add(x)
    assert len(marks) == n and min(marks) == 0 and max(marks) == diameter
    # All sets use one orientation of pairs, including equal pairs only for sums.
    ordered = sorted(marks)
    sums = {a+b for j,b in enumerate(ordered) for a in ordered[:j+1]}
    diffs = {b-a for j,b in enumerate(ordered) for a in ordered[:j]}
    max_gaps = [max(b-a for a,b in zip(v,v[1:])) for v in map(sorted,(diffs,sums))]
    assert max(max_gaps) <= tolerance
    assert all(x in diffs for x in range(step,diameter+1,step))
    assert all(x in sums for x in range(0,2*diameter+1,step))
    assert len(diffs) >= m*(m-1)//2 and len(sums) >= m*(m+1)//2
    return [n,tolerance,m,k,diameter,*max_gaps]


if __name__ == '__main__':
    rows = [check(n,f) for n in (71,97,128,155,256) for f in (113,193,n*n//3,2*n*n+5)]
    print(json.dumps(dict(columns=['n','gap_limit','core_size','k','diameter','max_difference_gap','max_sum_gap'],rows=rows),indent=2))
