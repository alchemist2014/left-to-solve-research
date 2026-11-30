"""Compare two exact formulations of synchronized, capacity-limited work windows."""
from functools import lru_cache
from itertools import combinations_with_replacement, product


def sorted_queue_cost(jobs, crews, limit):
    """Enumerate feasible single-crew queues, then group by descending load."""
    best = sum(jobs)
    seen = set()

    def place(i, loads):
        nonlocal best
        key = i, loads
        if key in seen:
            return
        seen.add(key)
        if i == len(jobs):
            best = min(best, sum(loads[::crews]))
            return
        job = jobs[i]
        for j in range(len(loads) + 1):
            if j < len(loads):
                if loads[j] + job > limit or (j and loads[j] == loads[j - 1]):
                    continue
                new = list(loads)
                new[j] += job
            else:
                new = list(loads) + [job]
            place(i + 1, tuple(sorted(new, reverse=True)))

    if any(job > limit for job in jobs):
        return None
    place(0, ())
    return best


def session_cost(jobs, crews, limit):
    """Partition into windows and independently enumerate crew assignments per window."""
    @lru_cache(None)
    def window(mask):
        tasks = [job for i, job in enumerate(jobs) if mask & (1 << i)]
        best = limit + 1
        for assignment in product(range(crews), repeat=len(tasks) - 1):
            loads = [0] * crews
            for job, crew in zip(tasks, (0,) + assignment):
                loads[crew] += job
            best = min(best, max(loads))
        return best

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        best = float('inf')
        sub = mask
        while sub:
            if sub & (mask & -mask):
                cost = window(sub)
                if cost <= limit:
                    best = min(best, cost + solve(mask ^ sub))
            sub = (sub - 1) & mask
        return best

    result = solve((1 << len(jobs)) - 1)
    return None if result == float('inf') else result


if __name__ == '__main__':
    tested = 0
    for n in range(1, 6):
        for jobs in combinations_with_replacement(range(1, 5), n):
            for crews, limit in product((2, 3), range(2, 7)):
                assert sorted_queue_cost(jobs, crews, limit) == session_cost(jobs, crews, limit)
                tested += 1
    print(f'Exact optima or infeasibility agreed for {tested} instances.')
