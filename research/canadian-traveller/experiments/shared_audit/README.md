# Independent checks for shared road reports

These checks use the static single-closure model in `experiments/SHARED.md`. They measure guarantees under the specified map, direction flags and truthful answers. They give no information about actual road conditions.

## Reproduce the checks

Use Python 3.11 or newer and a C++17 compiler. The independent checkers use the Python standard library. The optional integration test also runs the study's numerical optimizer and requires SciPy. Run the following Bash commands from the project root, with the pinned map inputs at `experiments/local/raw.txt` and `experiments/local/raw.json`. For the historical comparison, also provide the pinned `experiments/local/budgets-original` and `experiments/local/intervals` archives.

```sh
WORK=$(mktemp -d)
MAP="$WORK/map.txt"
DATA=experiments/results/shared
A=experiments/shared_audit
nice -n 19 python3 -B - "$MAP" <<'PYTHON'
from pathlib import Path
import sys
from experiments.deadline_audit.run import sites_and_hashes, export_map
sites, _ = sites_and_hashes("original")
export_map("original", sites, Path(sys.argv[1]))
PYTHON
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/replay.cpp" -o "$WORK/replay"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$A/prices.cpp" -o "$WORK/prices"
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/shared/oracle.cpp -o "$WORK/subject"
export CTP_SHARED="$WORK/subject"
export CTP_SHARED_AUDIT="$WORK/replay"
export CTP_SHARED_PRICES="$WORK/prices"
nice -n 19 python3 -B -m unittest discover -s experiments/shared_audit -t . -v
nice -n 19 python3 -B -m experiments.shared_audit.reference --map "$MAP"
```

`reference` reads the two frozen raw inputs under `experiments/local`. It uses only the site mapping from the JSON metadata. It contracts the raw graph with `experiments.deadline_roads`, traces raw incidences and directional reversals, and reconstructs the canonical chain export byte for byte. It checks the protocol and input fingerprints. The resulting index under `experiments/local/shared-audit` is disposable. It holds the raw IDs, lengths and permission bits of every retained chain, source distances, and Python replacement distances from `ctp.fast_deadline`. The study uses separate C++ replacement calculations.

Each `--plan` takes a unique label, a rule and a file path. Each `--proof` takes a rule and a file path. Both accept plain JSON or gzip. The following commands check the five optimized lists, all comparison lists and the five lower certificates. For each rule check that the `lower` value matches the `reports` count for its corresponding final plan. The expected counts, in order, are 533, 304, 188, 156 and 133. The zero-report list guarantees 2,158 of 3,660 ordered trips.

```bash
plans=(--plan none none "$DATA/none.json.gz")
proofs=()
for rule in individual 100m 250m 500m full
do
  plans+=(--plan "$rule-plan" "$rule" "$DATA/$rule-plan.json.gz")
  plans+=(--plan "$rule-dedup" "$rule" "$DATA/$rule-dedup.json.gz")
  plans+=(--plan "$rule-regroup" "$rule" "$DATA/$rule-regroup.json.gz")
  proofs+=(--proof "$rule" "$DATA/$rule-lower.json.gz")
done
nice -n 19 python3 -B -m experiments.shared_audit.verify --map "$MAP" \
  "${plans[@]}" --receipt "$WORK/panels.json"
nice -n 19 python3 -B -m experiments.shared_audit.thresholds --map "$MAP" \
  "${proofs[@]}" --receipt "$WORK/bounds.json"
nice -n 19 python3 -B -m experiments.shared_audit.recount --map "$MAP" \
  --baseline "$DATA/baseline.json.gz" --receipt "$WORK/prior.json"
```

For a separate exploratory archive of disjunctions, use `verify --map "$MAP" --clauses "$DATA/cuts.jsonl" --receipt "$WORK/clauses.json"`. A clause replay checks necessity for each disjunction. The separate `bounds.py` module reconstructs the finite states and certifies integer packing trees for this formulation.

## Upper witnesses and necessity clauses

A plan lists `reports` as triples of chain ID, zero-based start in stored order, and positive segment count. Its `trips` rows give ordered site keys, informed clear distance, claimed minimum clear distance and macro path. Both distances are integer centimetres. In the zero-report baseline only, a claimed infeasibility has length `-1` and an empty path.

For each path the checker visits every raw position in traversal order. A deletion that disconnects this source is omitted for this pair only. Otherwise a missed failure requires a return to the chain entry along the already travelled prefix, followed by shortest recovery with the chain removed. The first irreversible segment is still observable from its own tail. Traversing it prevents a return from subsequent positions. Both the clear and recovery caps include equality.

For minimum clear length, an admissible path of length L supplies the upper witness. The checker tries to reach the target by L minus one centimetre. For a claimed failure it tries the entire cap. Reverse search starts at the latest admissible target arrival. A predecessor's latest departure is the smaller of the downstream deadline less travel and the last departure meeting the unreported failure constraint. The last unreported position in travel order is the hardest. A source-disconnecting failure imposes no deadline.

Subtracting the clear distance from the source gives available slack. By the triangle inequality this slack cannot increase over a reverse step. A maximum-priority queue therefore needs only the largest attainable slack at each vertex. A nonnegative label at the source refutes the claim.

A necessity clause supplies a pair and a list of directed arc IDs with positive thresholds. A literal requires the entire terminal suffix of its arc. Its negation grants one fewer position in that direction. Arc IDs follow macro ID order, forward before reverse when both exist. Other directions are unrestricted, including inconsistent opposite-direction allowances. No path by twice the clear optimum proves the disjunction necessary.

## Price certificates

Each proof gives a positive integer `den` and a list of `claims`. Each claim gives source key, target key, integer price minimum and a list of triples of directed arc ID, suffix depth and positive integer weight. A route pays each weight whose threshold is at most the number of late positions on that traversal. At an arc with several weights, the applicable charges add.

`prices.cpp` searches backwards. At every junction a label records remaining budget and departure slack. Start with the claimed price and the full clear cap. For each incoming arc enumerate cumulative price levels. Each level permits departure up through the last time that avoids the next unpaid threshold. The queue prioritizes the largest remaining budget, breaking ties by the greatest slack. Both coordinates are nonincreasing in reverse traversal. A popped label is dominated if a previously popped label at this junction has at least as much slack. Reaching the source with a positive remainder refutes an overstatement. Exhausting the queue refutes an understatement.

For any physical list, the total of all trip price minima is bounded by the sum of all weights whose suffixes the list covers. Consider one chain at a time. Its greatest covered threshold at each end determines all such revenue. `bounds.cover` computes the minimum price of the two endpoint sets by a prefix dynamic program over every legal last interval. The largest nonnegative difference between revenue and `den` times cost is the chain penalty. Subtract each penalty once from total trip minima and take the ceiling after division by `den`. This gives an exact integer lower bound for the whole panel. An optimum is established only when this bound matches a fully checked common list under the same rule.

## Branch certificates

`thresholds` checks direct price proofs and binary trees. Run it with the same arguments as `prices`.

```sh
nice -n 19 python3 -B -m experiments.shared_audit.thresholds --map "$MAP" \
  --proof 100m "$DATA/100m-lower.json.gz" --receipt "$WORK/branches.json"
```

A split is `["split", a, q, deficient, paid]`. The left child assumes at least one of the final q positions of directed arc a is unreported. The right child assumes the entire suffix is reported. Each child is itself a split, a direct price proof, or `["empty"]` for an independently checked contradiction. A wrapper `{"tree": root, "proofs": [proof, ...]}` allows `["use", i]` to name the proof at zero-based index i. The checker reprices every trip in every stored proof once. All price minima apply to unrestricted paths.

For a chain of n segments let f and r be the exact lengths of uninterrupted coverage from its two ends. Incomplete coverage has f + r < n. A report joining the ends across the gap would change these lengths. Thus the two minimum interval counts add. Complete coverage has (f, r) = (n, n) and costs the minimum for all n segments. Every split restricts one depth to an integer interval. In the incomplete case it suffices to consider its lower endpoint and each priced threshold inside it. Reducing a depth to the last such level preserves all revenue and cannot raise cost. The full case is separate. We compare the unconditional maximum to the independent endpoint calculation in `prices`.

When a purchase is forced, the largest difference between revenue and scaled cost can be negative, including on a chain with no tolls. Subtract each signed maximum before division. A branch with no possible coverage is discarded. The least lower bound among all other leaves applies to every list.

## Other checks

`recount` verifies the prior budgets and intervals archives against their frozen manifests. It visits every position of each earlier minimum-price witness and reconstructs the ordered report digest. It checks the sum of per-trip prices, the union of identical physical intervals, and an independent minimum regrouping cost. It relies on prior optimality checks for those earlier studies.

The raw test suite enumerates every legal interval subset in each tiny fixture, every simple clear route and every single deletion. It computes damaged shortest distances directly on the original graph by Floyd-Warshall. The tests cover ties, exact cap boundaries, oversized singletons, mandatory bridges, partial reversals, opposite directions, permuted IDs, shared rerouting and perturbed certificate fields. The integration tests compare the study's optimizer and both price algorithms against independent raw enumeration. They exercise partial panel recovery, validate fresh clear lengths and force overloaded chains before checking the repriced claims.
