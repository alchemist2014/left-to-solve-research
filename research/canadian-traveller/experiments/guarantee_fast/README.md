# Guaranteed directed routing runner

Build from the project root using C++17 and the Boost.Multiprecision headers.

```sh
D=$(mktemp -d)
export CTP_GUARANTEE_RUNNER="$D/runner"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/guarantee_fast/runner.cpp -o "$CTP_GUARANTEE_RUNNER"
nice -n 19 python3 -B -m unittest -v experiments.guarantee_fast.test_runner experiments.guarantee_fast.test_cap
```

Run `runner GRAPH_FILE`. The file starts with `n m`, followed by one row
`u v cm forward reverse` per physical link. IDs start at zero. Direction
bits permit u to v and v to u. All lengths are positive integers. A link's
single status covers both permitted directions. Total graph length is
limited to `2^62 - 1`, with at most `2^31 - 2` vertices and `2^31 - 1`
links subject to available memory. Walk totals use arbitrary precision.

Feed one request per line on standard input.

```text
id s t mode count [failed link IDs]
```

The unsigned request ID fits in 64 bits. The failed IDs must be distinct.
There is no public failure budget. Only the simulation world receives these
IDs. The policy observes local statuses, requests an individual status when
the mode permits, and executes known-open steps. See the [study protocol](../GUARANTEES.md)
for definitions of modes 0 through 6. The default search limit is 128
settled vertices. The model assumes fixed closures, a
surviving route, exact remote answers without delay and free local disclosure.

Run `runner GRAPH_FILE --fewer` for the [follow-up](../FEWER_CHECKS.md).
This option changes the code on every request in the process. Codes 0
through 6 select `plain`, `previous`, `flat100`, `flat500`, `scale3`,
`scale8` and `scale16` in that order. All seven use mode 4's marks and a
limit of 65,536 settled vertices per witness search, including the start.
Only the route planner uses the selected prices. Its 128-bit unsigned
labels cover the largest permitted graph at 16 times physical length.
The witness search minimizes unknown links, then physical length.

Each response records physical link IDs in walk order and the exact time of
each remote query, measured by the number of steps already completed.

```text
id cost nsteps [link IDs] nchecks [step count and link ID for each query]
```

Use `runner GRAPH_FILE --cap` for [bounded travel](../DISTANCE_CAPS.md).
Request codes 0 through 8 select the rules in that table. Each response
uses the same fields as above, followed on the same line by

```text
searches cutoffs planned nplans [one scale multiplier per plan]
```

The first counter is the number of searches launched from an otherwise
uncertified successor. The next counts searches with no contact in 65,536
settled vertices. The third counts uses of the planned prefix, including
those cutoffs. The list records the initial choice and each replan after
new failures. A trip that starts at the destination needs no plan.
This search uses a single label at each vertex and the fallback guarantees
the requested distance. It need not minimize queries.

Cost is physical length in graph units. A stranded walk retains its trace
and has cost `-1`. Bad input ends the process with a nonzero status.

Group requests by target to reuse immediate postdominators and reverse
shortest trees. Cache keys depend on the target, observed closures and
planning objective. The cache pins the current target's clear arrays and
stores differing entries of other arrays when this saves space. It retains
up to 256 nonclear forecasts. The 192 MiB target for array storage is
a soft limit. The pinned clear forecast and the most recent nonclear
forecast may together exceed it. Graph and search workspaces are separate.
The implementation reuses the network and compact array headers from
`../advance_fast`. Keep those headers with the source.

The independent small-graph tests determine postdominators by deleting
vertices, use Bellman-Ford for planning distances and recompute the full
mark closure at each decision. They compare entire walks and timed queries.
Other checks exercise equal-length ties, repeated visits, both search
limits with stale heap entries, cache eviction, planning scores above
2^64, a 20,000-link chain and malformed records.
