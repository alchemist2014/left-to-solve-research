# Run a trip and check its cost

These are offline research strategies. They assume fixed hidden closures, exact road costs, undirected travel and at least one surviving path. A real road may be one-way, become unsafe after entry or impose a penalty for turning around. No result on this page is a navigation recommendation.

## Four roads

Use the project root as the current directory. The example uses only the Python standard library. The recorded runs used Python 3.14.

```python
from fractions import Fraction
from ctp.graph import Graph
from ctp.short import run
from ctp.sim import simulate, audit, replay
from checks.short import expected

roads = [(0, 1, 31), (1, 3, 1), (0, 2, 32), (2, 3, 1)]
g = Graph(4, roads)
failed = {1}
world = simulate(g, 0, 3, failed, seed=4, strategy=run)
cost = audit(g, 0, 3, failed, world.log)
replay(g, 0, 3, world.log, seed=4, strategy=run)
mean, counts = expected(g, 0, 3, failed)

print("One trip", Fraction(cost, g.scale))
print("Mean", mean / g.scale)
print("Phase walks checked", counts["walks"])
```

Road IDs are zero-based input positions. Road 1 joins vertex 1 to vertex 3. A traveller who tries that side walks 31, sees the closure, walks 31 back and then takes the other route for 33. A traveller who chooses the other side first pays only 33. The mean of the traveller's own randomization is 349/4. With this seed the recorded journey cost 95. The checker visits nine phase walks, including both offsets and merged observation histories. See [the calculation](../paper/build/short.pdf#page=6).

The offline world holds the closure set. The traveller receives an attempted-edge callback that checks incidence at the current vertex and returns a Boolean. A successful trial walks the road. An unsuccessful trial leaves the traveller in place. Physical logs can be replayed using the decisions and past observations alone. `audit` separately uses ground truth to check honesty, continuity and total cost. For fractional lengths use `Fraction` objects. The graph scales lengths to integers. Divide raw costs and exact means by `g.scale`.

## General undirected strategies

| Intended use | Python entry point | Written analysis |
| --- | --- | --- |
| Simple policy with a formal graph proof | `ctp.short.run` | [Two offsets](../paper/build/short.pdf) |
| Stronger asymptotic coefficient without a blockage count | `ctp.selective.navigate` | [Selective returns](../paper/build/selective.pdf) |
| Same family with a public cap of at least two | `ctp.selective.navigate_budgeted` with keyword `k` | [Public cap](../paper/build/selective.pdf) |

Choose a strategy explicitly. The simulator also has a different historical default. For example, import `navigate` from `ctp.selective` and replace `strategy=run` by `strategy=navigate` in both the simulation and replay. The `expected` call above is specific to the short strategy. For the other rules see [the selective return checks](../checks/selective/README.md).

## Tree after deleting the source

For this special case, `ctp.size.navigate` uses the known upper bound `k`, the number of routes and their price spread. The default `mode="auto"` also considers the companion policy in `ctp.apex`. It chooses by the orders of the proved bounds, which can have large numerical constants. Use `mode="wide"` or `mode="narrow"` only to inspect a particular rule. Set `antichain=True` only when each route has at most one blocked edge as an input promise.

```python
from fractions import Fraction as F
from ctp.graph import Graph
from ctp.sim import simulate, audit, replay
from ctp.size import navigate

g = Graph(3, [(0, 2, 3), (0, 2, 4), (2, 1, 1), (0, 1, 7)])
closed = {0, 2}
options = dict(strategy=navigate, k=2)
w = simulate(g, 0, 1, closed, 17, **options)
replay(g, 0, 1, w.log, 17, **options)
print(F(audit(g, 0, 1, closed, w.log), g.scale))
```

The sample prints `15`. The traveller walks 4, returns 4 and takes the direct route for 7. Here road 2 can invalidate two routes. Road 0 lies on a route with both failures, so the stronger promise would be incorrect. The [route-count proof](../paper/build/size.pdf) and [finite checks](../checks/size/README.md) include an exact physical calculation even on very large hidden examples.

### One closure at most on any simple route

Under this stronger promise the [cyclic strategy](cyclic.py) needs no upper bound on the number of closures. It orders routes so a shared failure rules out consecutive choices. It samples from the original list for a price range, keeping excluded choices in the draw and remembering why each one failed. With M routes, k closures and K = k + 1, its expected ratio is bounded by K + 380M/K. The large constant limits the usefulness of this estimate for small maps.

Use the graph from the preceding example with only road 2 closed.

```python
from ctp.cyclic import navigate as cyclic

closed = {2}
w = simulate(g, 0, 1, closed, 17, strategy=cyclic)
replay(g, 0, 1, w.log, 17, strategy=cyclic)
print(F(audit(g, 0, 1, closed, w.log), g.scale))
```

The result is `13`. After paying 3 each way the traveller skips the other route through vertex 2 and pays 7 to arrive. With hidden closures the traveller cannot generally verify the promise. Section 7 of the [proof](../paper/build/cyclic.pdf#page=8) gives an example on which the same rule exceeds the estimate if failures can be nested. See the [exact checks](../checks/size/README.md#check-cyclic-search).

## Reproduce the short checks

```sh
python3 -B -m unittest tests.test_short tests.test_short_check tests.test_short_audit tests.test_formal
python3 -B -m checks.short --full --jobs 4
python3 -B -m checks.short_audit
```

The second command computes the complete five-family enumeration. Its output can be compared with [the stored family rows](../checks/results/short.json). The third validates the stored rows, recomputes the intersection of the two four-vertex families, checks graph and pair totals by connectivity masks, and expands every branch of 160 additional seeded multigraph cases. It does not rerun the full five-family enumeration. [Audit result](../checks/results/short_audit.json).

Across 9,220 labelled public maps, the five families contain 293,968 distinct assignments of maps and closures. For 2,527,152 feasible ordered cases, including the assignment and distinct terminals, the checks evaluated 21,110,328 phase walks. Counts refer to rule evaluations. Multiple rules can produce the same physical walk. The tests also compare all 11,904 raw bit tapes on 372 feasible ordered triangle cases including unused draws. The unit tests for the formal verifier check parsing of receipts. The mathematical verification is documented [separately](../formal/README.md).
