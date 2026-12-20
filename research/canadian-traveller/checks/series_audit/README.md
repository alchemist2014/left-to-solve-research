# Two-terminal series-parallel routing

[Read the proof](../../paper/build/series.pdf) or [inspect the online strategy](../../ctp/series.py). The proof concerns an undirected graph with a known static map and an obliviously chosen closure set of size at most k. A simple route must survive. Every open step can be retraced. This is offline research.

From the project root, use Python 3.14 and the standard library. For a small demonstration with automatic recognition, run

```python
from ctp.graph import Graph
from ctp.series import navigate
from ctp.sim import audit, simulate

roads = Graph(4, [(0,1,2), (1,3,2), (0,2,3), (2,3,3)])
world = simulate(roads, 0, 3, {1}, 9, strategy=navigate, k=1)
print(world.log)
print(audit(roads, 0, 3, {1}, world.log) / roads.scale)
```

The blocked edge is known only to the simulator. The travel cost here is 10, including the return. The policy ignores free incident observations until a crossing would be attempted. With k omitted the code uses the edge count. For effective bounds through 2,702 it follows the proof's deterministic restart rule. For larger bounds it uses the exact finite laws in the paper. Simulation seeds give reproducible runs. The mathematical result assumes independent random bits.

The ports must coincide with the series-parallel terminals. Recognition permits isolated unused vertices. A supplied expression is a flat sequence in postorder of rows `(kind, entry, exit, items)`. An `E` row has one physical edge ID in its items tuple. A series row `S` lists contiguous previously defined children in traversal order. A parallel row `P` lists children sharing both ports. All edges and children must be used exactly once. The root is last. A different valid expression can change the walk.

## Verification

```sh
python3 -OB -m unittest tests.test_series tests.test_series_cases
python3 -OB -m checks.series | cmp - checks/results/series.json
python3 -OB -m checks.series_audit.arithmetic | cmp - checks/results/series/arithmetic.txt
python3 -OB -m checks.series_audit.stress | cmp - checks/results/series/cases.txt
python3 -OB -m checks.series_audit.stress 0 | cmp - checks/results/series/actual0.txt
python3 -OB -m checks.series_audit.stress 1 | cmp - checks/results/series/actual1.txt
python3 -OB -m checks.series_audit.reference 200000 | cmp - checks/results/series/large.txt
```

- `checks.series` records the outcomes of the actual traveller, including every retraced edge. The reference constructs all hypothetical lists before evaluating decisions. It uses its own recursive crossing logic and checks distances against a separate shortest-path calculation. The two runs synchronize the ordering of independent coin draws. Their complete physical walks and random tapes must agree. The tiny expression assignments use a seed stream beginning at 4,750,131. The 10,000 generated maps start at seed 7,120,811 and use policy seeds 0 through 9,999. Those two groups use deliberately small controls. Seeds 52,931 and 52,932 use the prescribed settings on 2,707-edge examples.
- `stress` forces activation, exhaustion, deterministic and random cuts, missing a string of return signals, and positive pass resets. Its layout arguments select a prefix and a suffix example with the full parameters.
- `reference` alone samples artificial control settings and thresholds, starting at seed 20,264,711. These stress cases include variants of the ordering of the one-child nodes. To revisit one index i, pass arguments `1 i`. The independent model is intended for modest finite checks. The online implementation handles deeply nested inputs with an explicit stack.
- `arithmetic` checks exact integer and rational probability inequalities. The asymptotic guarantee still relies on the paper's proof.
