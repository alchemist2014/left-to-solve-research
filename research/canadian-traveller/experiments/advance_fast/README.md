# Directed route and advance-check runner

Build from the project root with C++17 and Boost.Multiprecision headers.
The tests use the standard library in Python 3.11 or newer.

```sh
D=$(mktemp -d)
export CTP_DIRECT_RUNNER="$D/runner"
nice -n 19 g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -Wpedantic \
  experiments/advance_fast/runner.cpp -o "$CTP_DIRECT_RUNNER"
nice -n 19 python3 -B -m unittest -v experiments.advance_fast.test_runner
nice -n 19 python3 -B -m experiments.advance_fast.resource_check
```

## Interface

Run `runner GRAPH_FILE`. The first line of the graph file is `n m`. Supply
`m` rows of `u v cm forward reverse` in physical edge order. Positive integer
lengths use centimetres. The two direction bits permit u to v and v to u
respectively. Vertices and edge IDs start at zero. A physical edge has one
shared status.

Each request on stdin is one line of `id s t k mode advance count [failed IDs]`.
The count must match the number of distinct failed IDs and be at most the
public upper bound `k`. The study uses `k = 88`. All runs observe incident
statuses for free. Set `advance` to 1 for additional individual checks, or 0
for local observation alone.

Each step has length `w` and indicator `b` equal to one if its edge is
mandatory at its tail given the failures learned so far.

| Mode | Objective, summed over steps |
| --- | --- |
| `0` | `w` |
| `100000` | `w + 100000*b` |
| `-1` | Fewest critical steps, then shortest distance |
| `-2` | `w*(4+b)` |
| `-3` | `w*(1+b)` |
| `-4` | `w*(1+4*b)` |

After learning all `k` failures, every mode follows a shortest route and
stops requesting checks. Each output line has the form
`id cost nsteps [edge IDs] nchecks [position edge-ID pairs]`. Cost always
uses actual centimetres. A stranded walk has cost `-1` and retains its
partial steps and checks. Malformed input terminates with a nonzero status.

## Implementation and checks

The policy receives only observation and movement callbacks. Iterative LT
dominators on reversed arcs identify critical steps. At each vertex the
nearest critical dominator starts a chain of mandatory physical links. A move
introduces the prefix before the shared chain suffix. Query that prefix in
order, skipping observed links and replanning immediately on a blockage.
The rule is a heuristic when multiple closures are possible.

Group requests by target for reuse. A forecast is keyed by the target and
the sorted set of observed failures. Reverse Dijkstra uses increasing
physical edge order, strict relaxation and vertex ID to break equal labels.
Each mode has its own tree. The cache keeps clear-graph arrays for the current
target and stores only changed entries when that saves space. The array
budget is 192 MiB, plus graph, working memory and any oversized active plans.

Input request IDs and `k` fit unsigned 64 bits. The graph accepts up to
`2^31 - 2` vertices and `2^31 - 1` links, subject to available memory,
with total length at most `2^62 - 1`. Length-weighted labels use 128-bit
arithmetic when 64-bit relaxation could overflow. Walk costs use arbitrary
precision.

The tests compare complete outputs with an independent edge-deletion
oracle and the Python traveller. The optional resource check verifies
all six objectives on a synthetic million-vertex cycle, then reports
runner time and peak child memory on Linux.
