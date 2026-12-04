"""Check all stored rays by a reversed ordered-pair transducer, without the discovery code."""
from collections import Counter, deque
from pathlib import Path
import json


def checker(graph, mask, zero):
    k = len(graph)
    g = graph + [[k, 0]]
    size = 2 * (k + 1)**2
    # State before reversal is the pair of *right* DFA states and carry into a column.
    def idx(x, y, c):
        return 2 * (x * (k + 1) + y) + c
    rows = [[[] for _ in range(size)] for _ in range(2)]
    initial = bytearray(size)
    accept = lambda x: zero if x == k else (mask >> x) & 1
    for x in range(k+1):
        for y in range(k+1):
            initial[idx(x, y, 0)] = int(accept(x) and accept(y))
            for a in (0, 1):
                for b in (0, 1):
                    for carry in (0, 1):
                        total = a+b+carry
                        rows[total % 2][idx(x, y, total // 2)].append(idx(g[x][a], g[y][b], carry))
    memo = {}
    def process(v, word):
        for bit in reversed(word):
            key = v, bit
            if key not in memo:
                memo[key] = bytes(min(8, sum(v[i] for i in inputs)) for inputs in rows[int(bit)])
            v = memo[key]
        return v
    # A sum has at most one diagonal pair, so its unordered count is ceil(ordered/2).
    def value(v):
        return (v[idx(k, k, 0)] + 1) // 2
    return bytes(initial), process, value


def run():
    records = json.loads(Path(__file__).with_name('results.json').read_text())['certificates']
    counts, closures, peak = Counter(), Counter(), 0
    eventual = Counter()
    unique = set()
    finite_exception_sets = []
    max_states = 0
    for c in records:
        initial, process, value = checker(c['graph'], c['final_mask'], c['zero'])
        r = c['ray']
        assert r['prefix'].startswith('1') and r['repeat']
        v = process(initial, r['suffix'])
        seen = set()
        while v not in seen:
            seen.add(v)
            assert value(process(v, r['prefix'])) == r['truncated_count']
            v = process(v, r['repeat'])
        counts[r['truncated_count']] += 1
        peak = max(peak, len(seen))
        if c['finite_four_witness'] is not None:
            assert value(process(initial, bin(c['finite_four_witness'])[2:])) == 4
        # Positive targets end, in least-significant-first reading order, with a one.
        pool = [initial]
        ids = {initial: 0}
        edges = []
        final = []
        for u in pool:
            row = []
            for bit in '01':
                target = process(u, bit)
                if target not in ids:
                    ids[target] = len(pool)
                    pool.append(target)
                row.append(ids[target])
                if bit == '1':
                    final.append(value(target))
            edges.append(row)
        max_states = max(max_states, len(pool))
        maximum = max(max(final), value(process(initial, '0')))
        if c['closure']:
            assert maximum == c['closure']['exact_global_cap']
        else:
            assert maximum == 4
        closures[maximum] += 1
        # Remove all vertices reached only by bounded-length words.  The survivors
        # lie downstream of a reachable cycle (including the cycle itself).
        deg = [0] * len(pool)
        for row in edges:
            for dest in row: deg[dest] += 1
        queue = deque(i for i, x in enumerate(deg) if x == 0)
        while queue:
            for dest in edges[queue.popleft()]:
                deg[dest] -= 1
                if deg[dest] == 0: queue.append(dest)
        recurrent_values = {final[i] for i, x in enumerate(deg) if x > 0}
        eventual[max(recurrent_values), 1 in recurrent_values] += 1
        if maximum == 4 and max(recurrent_values) < 4:
            # Recover all paths to a high-count final digit. Their predecessor
            # subgraph is acyclic, for otherwise a "4" accepts unbounded lengths.
            parents = [[] for _ in pool]
            for i,row in enumerate(edges):
                for v in row: parents[v].append(i)
            useful = {i for i,f in enumerate(final) if f == 4}
            backwards = list(useful)
            for i in backwards:
                for v in parents[i]:
                    if v not in useful:
                        useful.add(v)
                        backwards.append(v)
            assert not any(deg[i] for i in useful)
            targets = []
            paths = [(0,0,1)]
            while paths:
                i, lower, place = paths.pop()
                if final[i] == 4: targets.append(lower+place)
                for bit, v in enumerate(edges[i]):
                    if v in useful:
                        paths.append((v,lower+bit*place,2*place))
            # Direct physical pairs for every exceptional target.
            for target in targets:
                marks=[]
                for x in range(target+1):
                    if x == 0:
                        yes = c['zero']
                    else:
                        st=0
                        for bit in bin(x)[3:]: st=c['graph'][st][int(bit)]
                        yes = c['final_mask'] & (1<<st)
                    if yes: marks.append(x)
                mark_set = set(marks)
                assert sum(target-a in mark_set for a in marks if a <= target//2) >= 4
            finite_exception_sets.append(dict(graph=c['graph'], final_mask=c['final_mask'],
                                              zero=c['zero'], all_four_or_more_targets=sorted(targets)))

        g, f = c['graph'], c['final_mask']
        signature = 0
        states = [0,0]
        for j in range(1,128):
            if j > 1: states.append(g[states[j//2]][j%2])
            signature |= ((f >> states[j]) & 1) << (j-1)
        assert (signature, c['zero']) not in unique
        unique.add((signature, c['zero']))
    lines = Path(__file__).with_name('independent_languages.txt').read_text().splitlines()
    quadratic_signatures = {int(line.replace(':',''), 16) for line in lines[4:]}
    assert unique == {(sig, zero) for sig in quadratic_signatures for zero in (False,True)}
    return dict(records=len(records), distinct_zero_flag_languages=len(unique), certified_rays=counts,
                finite_exception_sets=finite_exception_sets, global_caps=closures, max_reverse_loop_vectors=peak, max_reverse_dfa_states=max_states,
                eventual_truncated_caps_with_singleton_rays={str(key):v for key,v in sorted(eventual.items())})

if __name__ == '__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
