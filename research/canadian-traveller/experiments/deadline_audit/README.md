# Independent checks for the single-deletion study

This directory audits the archived route choices for the seven promised distance factors and for arrival alone. It uses integer centimetres and individual physical statuses. It reads the historical map inputs under `experiments/local`. Reports of actual closures do not choose possible failures. The older compressed comparison map retains extra vertices near candidate reports.

## Reproduction

From the project root, use Python 3.10 or newer, a C++17 compiler and OpenSSL development headers with libcrypto. Set `D` to a scratch directory outside the source tree. The following commands assume the two archive folders from `experiments.deadlines` are complete.

```sh
D=$(mktemp -d)
export TMPDIR="$D"
A=experiments/deadline_audit
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/audit_test.cpp" -o "$D/test"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/check.cpp" -o "$D/check" -lcrypto
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/raw_check.cpp" -o "$D/raw_check" -lcrypto
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/profile.cpp" -o "$D/profile" -lcrypto
nice -n 19 "$D/test"
nice -n 19 python3 -B -m experiments.deadline_audit.driver_cases "$D"
nice -n 19 python3 -B -m experiments.deadline_audit.run "$D" compressed --jobs 2 --cross
nice -n 19 python3 -B -m experiments.deadline_audit.run "$D" original --jobs 2 --cross
nice -n 19 python3 -B -m experiments.deadline_audit.sample "$D"
nice -n 19 python3 -B -m experiments.deadline_audit.sample "$D" --extra
nice -n 19 python3 -B -m experiments.deadline_audit.sample "$D" --extremes
nice -n 19 python3 -B -m experiments.deadline_audit.profiles "$D" --jobs 2
```

The two full checks validate archive digests and metadata against the final manifests. Use `--wait SECONDS` to allow archives under construction to finish. Use `--targets 1306 3594` to run a limited check without the final manifest. Limited outputs carry the suffix `-subset`. Full and limited checks in the same scratch directory should run sequentially for a given map.

## Independent calculations

For the 95,257-link comparison, `run.py` reads the permissions and lengths directly from `mixed.txt`. For the original-segment comparison it uses the separately tested `experiments.deadline_roads.load` contraction on `raw.txt`. The site mapping comes from the `sites` object in `raw.json`. These inputs have fixed SHA-256 fingerprints. The only study-specific calculation reused for the full audit is the contraction, including its ordered segment lists and directional reversal offsets.

**Replacement distances.** For each destination, construct a clear shortest-path tree. The base path uses strict improvements, with permanent-distance ties broken by vertex and parallel ties by physical ID. Deleting a selected tree link affects only vertices in the subtree below that link. Other vertices keep a complete shortest suffix. Inside the subtree, seed each vertex with its cheapest surviving direct exit plus the clear suffix beyond the exit. Run reverse Dijkstra within that subtree, omitting both directions of the failed physical link. The first exit of any surviving route gives an eligible seed. Conversely, every seed has a surviving suffix. The resulting distances are exact. Stop when the departing tail and all affected sources have permanent distances, or the queue empties. A deletion outside a source's selected path retains its clear optimum.

**Witnesses.** Reconstruct the clear base path independently. Also replay the archived optimized path in its reported order, requiring permitted directions, no repeated vertex, the stated destination and a valid clear cap. A deletion impossible from the source is outside the promise and costs zero. Otherwise, compare the distance traveled to the failed tail plus its optimal recovery against the informed optimum in that deletion world. A chain segment at offset `x` costs two traversals of `x` plus recovery from the entry vertex if the prefix can be reversed. With no such return, the segment must be checked. Equality at the deadline is sufficient. Compare both the count and SHA-256 of ordered, space-separated decimal IDs, with no trailing space or newline.

**Optimization.** The C++ solver starts with its own selected shortest path. It receives no saved incumbent or bound. Each queued prefix has key `(distance already traveled + clear remaining distance, checks already spent, vertex)`. The first coordinate never decreases on an arc by the triangle inequality. Thus at a given vertex prefixes leave the queue in order of increasing travel time, with equal times ordered by price. An earlier arrival at no higher price can take the same suffix and pay at most as much. Retain every strict price improvement at each vertex. This also removes cycles since lengths are positive and charges nonnegative. Discard prefixes exceeding the clear cap or unable to improve the current pair of query count and clear length. For arrival alone the cap is absent, but a tail with no recovery still requires a check whenever its deletion is feasible from the source.

**Independent ordering check.** With `--cross`, a second optimization on the same replacement distances processes whole check counts in increasing order, breaking ties by earliest possible finish. At each vertex, retain strict improvements in travel time. The first destination gives the optimal score. For factor two, continue to collect every destination with strictly shorter length as the price rises. Compare the resulting scores against the time-first search. This check evaluates the charges by scanning the reversible tails and multiplying both sides of the deadline inequality. Omitting `--cross` runs the time-first search and witness checks alone.

**Budget traces.** The factor-two CSV records the initial shortest-path score, then each strict improvement at the destination in queue order. The columns are `s,t,checks,length`. A cheaper shortest-path tie can supersede the initial row at identical length. Keep the least check count at each length for the undominated frontier. For a given clear budget, the least score among all recorded lengths within the budget is optimal. Any missing improvement would have an undominated prefix at every vertex and would survive every pruning test before its destination label. The trace supplies scores. It contains no extra routes or check lists.

## Checking replacement distances on the original map

The separate `profiles` command reads no saved routes. For every destination, it checks all clear suffix distances at retained vertices against reverse Dijkstra in `raw.txt`. For every direction of every permitted chain, it traverses the original segment list, verifies the length and reversal offsets, and directly searches for the optimal recovery after deleting each departing segment. Those checks cover all tails needed to price any retained simple route, including routes outside the archives.

For each of the 3,660 source and destination pairs, the same command expands a selected clear shortest path. For a predicted finite replacement, A* computes the exact distance from the original source to the target after removing the raw physical ID. For an infinite prediction, a bidirectional reachability search must prove disconnection. Two deductions save repeated source searches.

* Every deletion off the selected path leaves an actual raw shortest route available.
* At an interior vertex of degree two in the unmodified physical graph, any simple source-to-target route uses both incident links or neither. Thus either deletion gives the same source optimum. This test counts even unavailable directions and uses no pruning of leaves. The optional `--explicit` switch turns off this deduction.

These cases are counted separately. Neither deduction reduces the directed-tail checks. In the profile audit only, a raw A* search can end early when the minimum queued estimate is attained by a selected clear suffix that avoids the failed ID. A separately constructed tree on the uncompressed graph identifies such suffixes.

## Direct original-segment sample

The sample uses four short trips in opposing directions between sites 5256 and 7644 and between 3594 and 3837, plus 5627 to 7644 and 4399 to 5627. The latter two include loss of reversal after a reversible prefix. The supplementary `--extra` cases 54385 to 24136 and 51501 to 5627 require checks even with no travel cap. The `--extremes` cases were selected after the original-map price sweep. They cover one of the largest factor-two savings (20935 to 45517), the largest remaining factor-two cost (3594 to 24136), the longest clear trip (16657 to 25728) and the largest arrival-only cost (51501 to 50955). These trips were chosen for edge cases, so the results do not estimate frequencies.

The second optimizer reads the entire directed `raw.txt` graph, preserving every physical ID. It computes clear distances to the target and performs A* searches from actual sources and tails, skipping the failed ID in either direction. The old clear distances are consistent lower bounds after any deletion. Distances are cached within each trip. A price-first search on raw segments retains strict improvements in traveled distance at each vertex. It independently minimizes checks and then length under each factor. The macro data are used to decode archive paths and compare predictions. The direct optimizer uses no chain information.

The direct optimizer also checks the entire factor-two budget frontier by continuing its price-first search after the first destination. Only successively shorter arrivals can add points. It compares that list against the time-first solver after removing any superseded baseline.

All twelve source sweeps explicitly consider every physical ID, including discarded roads, without either source deduction or the early suffix test. For targets 7644, 24136 and 45517 on the first trip of each set, the audit also evaluates every permitted directed raw departure after deletion of its own physical ID. On departures represented by complete permitted chains it compares the exact recovery distance against the chain prediction and checks each reversal offset. Other directed departures have no corresponding full-chain prediction. For these it checks whether a clear shortest first step survives, which determines whether the recovery distance must change.

## Files and scope

* `VIEW-audit.json` gives per-target and total counts, clear-length sums, input fingerprints, search statistics and timings. Timings depend on host load. The audit does not attempt to reproduce internal counters of the study solver.
* `VIEW-frontier.csv` holds the factor-two scores. The associated JSON includes the CSV hash.
* `profiles-audit.json` reports the uncompressed distance checks across all targets. `profiles.jsonl` records the same per-target counts in completion order.
* `sample-audit.json` separates work on the sampled witnesses and raw optimization from the additional source and directed-tail sweeps. Counts of physical IDs summed across trips refer to trip and failure combinations. The sample input hashes can be checked against the original full audit.
* `sample-deletions.csv` gives each distinct sampled witness segment and tail, source optimum, tail recovery, chain ID, travel-order position, number of returnable tails and chain size. Positions start at zero. A distance of `-1` denotes no route. Supplementary files use the prefixes `extra` and `extremes`.
* `audit_test.cpp` uses explicit Floyd-Warshall tables on expanded tiny graphs, enumerates every simple path of the retained graph and compares both macro label orders, the segment optimizer, individual charges, length tiebreaks and all attainable clear budgets. `driver_cases.py` checks file handling and deliberate malformed or suboptimal records.

The calculations concern a static graph and at most one unavailable physical link, with infeasible source worlds excluded. They give no assurance about actual passability, timing, multiple closures, sensors or safety.
