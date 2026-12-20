# Testing the adaptive strategy on series-parallel networks

[Read the proof](../../paper/build/history.pdf) or [inspect the online implementation](../../ctp/adaptive_series.py). The bound is asymptotic. The map is undirected, edge lengths are positive rationals, and closures remain fixed. At least one route survives. The entry and destination must be the two terminals of a valid series-parallel expression.

## A repeatable trip

From the project root with Python 3.14 and the standard library, run

```python
from ctp.graph import Graph
from ctp.adaptive_series import navigate
from ctp.sim import audit, simulate

edges = [(0,1,2), (1,3,2), (0,2,3), (2,3,3)] + [(0,3,200)]*27
roads = Graph(4, edges)
for seed in (1, 2):
    w = simulate(roads, 0, 3, {1}, seed, strategy=navigate, k=31)
    cost = audit(roads, 0, 3, w.blocked, w.log)
    print([a.edge for a in w.log], cost / roads.scale)
```

Seed 1 tries the shorter road, learns that its second edge is blocked and returns. The attempted IDs are `[0, 1, 0, 2, 3]`, and travel costs 10. Seed 2 starts with the longer approach and reaches the destination for 6. The 27 long parallel edges put the example above the threshold for the randomized strategy. They are never competitive on this trip.

Only the simulator receives the set `{1}`. The policy can query a road at the current location. Its callback moves along an open edge, and reports a closure without moving otherwise. A bound through 30 after truncation to the edge count triggers deterministic restart. Omitting the bound uses the edge count. Supply a decomposition with the same [validated postorder format](../series_audit/README.md) as the first series-parallel strategy or let the program recognize the network.

## Exact comparison

The proof uses fresh independent random bits. Simulation instead couples both models to identical reproducible words. The first word picks the shift. Every visited branching node in the fixed option tree takes a bit for order. Each regular failure consumes a mark word and a signal word, including when that signal is certain or impossible. A failure during a pass takes neither word. Its deletion and contribution to activation persist.

```sh
python3 -OB -m unittest tests.test_adaptive_series tests.test_adaptive_series_cases tests.test_adaptive_series_rare
python3 -OB -m checks.adaptive_series small | cmp - checks/results/adaptive_series/small.json
python3 -OB -m checks.adaptive_series random | cmp - checks/results/adaptive_series/random.json
python3 -OB -m checks.adaptive_series prescribed | cmp - checks/results/adaptive_series/prescribed.json
```

| Group | Feasible runs | Failure records | Right failures | Obsolete bound exceeded |
| --- | ---: | ---: | ---: | ---: |
| Ordered binary expressions through four edges | 5,394 | 2,571 | 105 | 0 |
| Generated, varied controls | 12,000 | 13,797 | 462 | 2 |
| Generated, prescribed parameters | 8,000 | 253,993 | 935 | 38 |
| Total | 25,394 | 270,361 | 1,502 | 40 |

The small group enumerates 10,788 expressions and open or closed assignments with edge lengths one or two, and takes one random tape per feasible assignment. Its seed stream starts at 8,715,433. The generated groups use instance seeds 197,274,547 + i and 8,761,110 + i respectively and policy seed i, beginning at zero. The first two groups force unusual control settings to exercise rare branches. Only the third group uses the exact parameters of Theorem 1 throughout. The groups count executions, including repeated map shapes.

Every input is run online and replayed from the endpoint responses. The [offline verifier](reference.py) independently constructs the hierarchy before drawing the shift. It has the hidden set and a reference shortest route. It uses the separate expression, distance and physical traversal routines in [the earlier series audit](../series_audit/reference.py). Both solvers agree on the complete motion log and length, private words, physical option order at each search, chosen prices, positions, window ends, summarized histories and each regular failure's record, rounded signal probability, mark label, tail status and signal outcome.

One diagnostic deliberately attempts the obsolete bound from the initial prices. At coverage, the verifier also evaluates the corrected bound from the residual graph. A mismatch of the latter stops the run. It checks the joint interval bound above each common history mean, the deficit and variance estimates for the preceding block, the charge on an accepted increase, and local price comparisons. The tests include positive costs for a hidden cheaper approach, exposure to a possible activation and a missed share during physical backtracking.

A separate [Lean file](../../formal/History.lean) verifies the interval inequality and parts of the error accounting. These checks leave the probabilistic analysis and the correspondence between the graph and the accounting in the written proof. The optional asymptotic corollary uses a different choice of parameters.
