"""Compute positive targets occurring infinitely often using the original MSB adder."""
import json
from collections import deque, Counter
from pathlib import Path
from check import PairCounter

def spectrum(row):
    c = PairCounter(row['graph'], row['final_mask'], row['zero'])
    init = c.read(c.initial, '1')
    ids, states = {init:0}, [init]
    edges = []
    for u in states:
        dest = []
        for bit in (0,1):
            v = c.step(u,bit)
            if v not in ids:
                ids[v] = len(states)
                states.append(v)
            dest.append(ids[v])
        edges.append(dest)
    indegrees = [0] * len(states)
    for row_edges in edges:
        for i in row_edges:
            indegrees[i] += 1
    queue = deque(i for i,d in enumerate(indegrees) if not d)
    while queue:
        for i in edges[queue.popleft()]:
            indegrees[i] -= 1
            if not indegrees[i]:
                queue.append(i)
    tail = {c.value(v) for v,d in zip(states,indegrees) if d}
    return max(tail), 1 in tail

def main():
    source = json.loads(Path(__file__).with_name('results.json').read_text())['certificates']
    counts = Counter(spectrum(row) for row in source)
    print(json.dumps({str(key):v for key,v in sorted(counts.items())},indent=2))

if __name__=='__main__':
    main()
