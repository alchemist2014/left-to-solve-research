# Independent check of the interval-report experiment

The checker solves the original-segment, single-closure study in `experiments/INTERVALS.md`. Each ordered trip has four report ranges. For each range the requested frontier includes the minimum price and every strict improvement in clear length through 20 reports above that price. The checker computes this list before reading the corresponding archived witnesses. It accepts any legal route attaining each point and checks its canonical reports in order.

## Reproduce

Use Python 3.10 or later, a C++17 compiler and OpenSSL development headers with libcrypto. From the project root, choose an empty scratch directory for D. The original map, site metadata and completed interval archives must be under `experiments/local`. The full check accepts `--wait SECONDS` to allow the archive generation job to finish.

```sh
D=$(mktemp -d)
export TMPDIR="$D"
A=experiments/interval_audit
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/interval_test.cpp" -o "$D/test"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/verify.cpp" -lcrypto -o "$D/verify"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/direct.cpp" -o "$D/direct"
nice -n 19 "$D/test"
nice -n 19 python3 -B -m experiments.interval_audit.driver_test "$D/verify"
nice -n 19 python3 -B -m experiments.interval_audit.direct_test "$D/direct"
nice -n 19 python3 -B -m experiments.interval_audit.run "$D" --jobs 4
nice -n 19 python3 -B -m experiments.interval_audit.direct "$D"
```

## What is independent

The driver reuses the preceding audit's map exporter. It shares the study's contraction and writes the resulting graph to `map.txt`, with its original vertex IDs in `vertices.txt`. The C++ loader walks every chain in the unmodified raw map, checks original incidence and direction, sums lengths for each permitted traversal, and verifies each reversal offset. It checks that interior vertices are distinct and that discarded components meet the represented graph at most once, even with direction ignored. A discarded component cannot furnish a simple bypass between represented vertices.

The C++ checker uses `deadline_audit/audit.hpp` for exact clear and deleted-link distances. In the clear tree rooted at a destination, deleting a tree link can invalidate only the subtree above it. A reverse search seeded at all possible first exits from that subtree determines the affected distances. This computation uses no optimization labels or replacement tables from the Python study. The original map profile tests are described in `deadline_audit/README.md`.

For each directed chain the checker builds the interval prices from raw segment lengths, including the positions beyond a loss of reversibility. For each nonempty suffix it enumerates every legal endpoint of a report that starts at the first position. A single segment may exceed the cap. The value is one plus the smallest remaining suffix price among those choices. This recurrence suffices because intervals covering consecutive required positions can be trimmed to a disjoint partition without adding a report or increasing any interval length. The unrestricted case includes the endpoint of the chain.

A globally compulsory chain has zero paid queries because its deletion precludes travel from this source. The checker separately computes the cost of covering all its positions for comparison with the archived surcharge. For each other traversal, a tail that cannot recover at all requires coverage even for arrival alone. These tail positions form a suffix, giving a fixed per-arc price independent of travel time. Reverse integer Dijkstra computes the arrival-only minimum and lower bounds from all vertices. Compulsory chains cost zero throughout this search. Prices above the baseline cost may be discarded because the baseline already has the best possible clear length.

## Search and stopping conditions

The queue orders prefixes by distance traveled plus the clear shortest distance remaining, then by reports spent. The primary key never decreases along a step, and a step with unchanged primary key cannot reduce spend. At any fixed vertex, an earlier prefix with no greater spend dominates a later prefix. The charge to traverse a chain cannot fall when entry is later, because the late suffix can only grow. Thus a strict spend improvement at the same vertex is necessary to retain another prefix. Positive lengths and nonnegative charges exclude cycles by this rule.

The checker prunes a prefix when its earliest possible finish exceeds twice the clear optimum or its spend plus the arrival-only lower bound exceeds the current budget. Once a target label is permanent, later labels cannot improve its distance. They can add a frontier point only if they cost less. On reaching the arrival-only price, no cheaper point remains.

The first budget is the smaller of the independently priced baseline and the arrival-only price plus 20. If no plan fits, the next trial doubles the budget and adds one, capped at the baseline. Once a plan fits, every cheaper plan fits, so the least price in that search is globally optimal. A final trial extends through that minimum plus 20 if the first successful trial stopped short and a faster plan is still possible. The baseline always bounds the useful price range. If a clear shortest route has already been reached, no larger budget can help. The emitted scores increase strictly in price and decrease strictly in clear length.

## Ordered reports and checks

For each stored path the verifier evaluates every individual tail under deletion of its physical segment and excludes globally impossible worlds. It checks the resulting physical IDs against the late suffix used for pricing. A separate forward scan forms canonical reports in traversal order, beginning at the first required position, ending as late as permitted and never crossing a chain boundary. The unrestricted rule covers only that suffix. Commas separate decimal IDs within a report, spaces separate reports, and no trailing whitespace is added. Both report count and SHA-256 of this sequence must match the path record.

The small oracle deletes physical IDs in the expanded graph, computes replacement distances by repeated relaxation, enumerates simple paths and checks interval minima by a subset-cover search. Tests include equality at the report and travel caps, oversized singletons, forced chains, reversed unequal lengths, lost reversal, a retained degree-two site, 421 segments, tied shortest routes, empty initial searches and extra improvements beyond the first successful search. Driver tests include a valid-key swap, omitted frontier points, wrong group boundaries, stale metadata and malformed road data.

The additional `direct` check expands all stored paths of ten selected original-map trips. For each distinct trip and segment it computes a source optimum by skipping the failed raw ID in both directions, and similarly computes the tail's recovery. It does this on the original graph with no suffix shortcut or degree-two deduction. These searches use the earlier audit's raw A* implementation. A separate Python prefix-sum calculation reconstructs the reports from the resulting required positions. This sample checks path pricing and ordered digests. The full frontier optimization uses the contracted representation.

## Output files

* `interval-audit.json` binds both protocols, raw map and site bytes, exported graph and vertices, executable, archive manifest, each target's gzip bytes and independent score lines. It includes counts for each target and range. The field `labels` sums the recorded study counters. The field `search_labels` counts permanent labels of the independent time-first searches, including any repeated trials.
* `interval-scores.jsonl` contains 14,640 rows in increasing target and source order, then 100 m, 250 m, 500 m and unrestricted reach. Each row lists independently computed metadata and ordered pairs of report count and clear centimetres. The corresponding paths and report digests are retained in the identified gzip archives.
* `direct-sample.json` binds the second replay to the complete audit, its own executable and the selected archives. It counts unique chain paths within a trip once for direct travel and deletion work. Report counts include every archived plan.

All claims concern a static hypothetical service with at most one closed physical segment and a surviving route from the source. The checks give no assurance of actual road conditions or report availability.
