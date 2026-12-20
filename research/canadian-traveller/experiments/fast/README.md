# Bridge benchmark runner

This C++17 port runs the known-budget strategy in `ctp/bridge.py` with ratio
4/3 and positive integer lengths. It uses Boost.Multiprecision headers for
integer square roots, exact rational phase thresholds and total walk cost.
Run these commands from the project root with GCC and Python 3.11 or newer.

```sh
D=$(mktemp -d)
export CTP_RUNNER="$D/runner"
nice -n 19 g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -Wpedantic \
  experiments/fast/runner.cpp -o "$CTP_RUNNER"
nice -n 19 python3 -B -m unittest -v experiments.fast.test_fast
```

## Stream format

Invoke `runner GRAPH_FILE [--trace]`. The graph file begins with a line
`n m`, followed by `m` whitespace-separated triples `u v length` in physical
edge order. Vertices and edges are zero-based. Edges are undirected and
lengths are in centimetres. Parallel edges and loops keep their IDs.

Each stdin line has the form `id s t k seed f e0 e1 ...`. Supply exactly
`f` distinct blocked edge IDs, with `f <= k`. The public bound is clamped to
`m`. Each stdout line gives `id cost nblocked nsteps` in input order.
`nblocked` counts failures observed along the walk. `nsteps` includes all
attempts, including failures and backtracking. With `--trace`, the same line
continues with one signed integer per attempt. Its magnitude is the edge ID
plus one. Positive means open and negative means blocked.

```sh
printf '2 2\n0 1 2\n0 1 5\n' > "$D/example.txt"
printf '7 0 1 1 0 1 0\n' | "$CTP_RUNNER" "$D/example.txt" --trace
# 7 5 1 2 -1 2
```

All input fields are unsigned decimal integers. IDs and seeds fit 64 bits,
`n` and `m` fit a signed 32-bit integer, and total graph length is at most
`2^62 - 1`. A draw can request at most 64 bits. Invalid input or a disconnected
request stops the process with a diagnostic on stderr and nonzero status.
Screen disconnected cases before submitting a batch.

## Reproducibility

Only the simulator holds the hidden set. The traveller observes one incident
edge per attempt. Its reusable Dijkstra trees are keyed by root and observed
failures. Iterative low-link DFS builds each frozen support. Eligible direct
vertices are sorted by ID, followed by eligible bridge sides in edge ID order.

For Python parity, pass `bitsource=SplitMix64(seed)` to `navigate` using
`from experiments.fast.splitmix import SplitMix64`. Each positive draw adds
`0x9E3779B97F4A7C15` to the state starting at the seed, mixes one word and
returns its high bits. A singleton choice consumes no word. These deterministic
trials measure the benchmark. The expectation guarantee assumes ideal bits.

After [preparing the local road tables](../roads/README.md), run
`nice -n 19 python3 -B -m experiments.fast.check_roads` for an optional
throughput check. It submits 16 seeds per ordered pair of distinct hospital
vertices under the 100 m primary closure set, then checks 16 evenly spaced
traces against Python, including audit and replay. Use `--per-pair` and
`--sample` to change the counts. Timing covers the runner call, including
graph parsing, and excludes Python preparation and verification.
