# Shared purchases and trip-specific checks

[Exact list sizes](../../paper/staged.tex) · [Allocation](../../paper/allocations.tex) · [Adding reports](../../paper/upgrades.tex) · [Checked results](../results/staged/) · [Audit code](../staged_audit/)

There are 3,660 ordered requests between 61 distinct historical site vertices. Every entry assumes static direction permissions, immediate and correct yes/no answers before departure, and at most one physical segment closed. For each request separately, a failure that makes it impossible is outside the distance requirement. Even one failure can do this for 3,238 requests, each with its own set of disconnecting failures. This is offline research. The data do not establish the availability of any present road, information channel or healthcare facility.

All studies use a distance limit of twice the shortest distance with full information in **each** feasible world. The answers refer to intervals along fixed chains, whichever direction the traveller uses. A single physical segment is always allowed, even if longer than the nominal range. Files use integer centimetres. The labelled plans come from [the shared study](../shared/README.md).

| Question | What is held fixed | Primary result file |
|---|---|---|
| How many shared checks before knowing the trip? | The private allowance per trip and 250 m rule | [common.json](../results/staged/common.json) |
| What if every allowance must use the start of one ordered list? | The same 250 m rule, with a common order | [nested.json](../results/staged/nested.json) |
| What is the shortest guaranteed clear path at each allowance? | One selected minimum shared list for the rule | [frontiers.json](../results/staged/frontiers.json) |
| How should allowances be distributed? | Same list, per-trip cap and sum of allowances | [panel.json](../results/staged/panel.json) |
| Who loses distance when the highest ratio is protected? | 188 shared checks, 20 per trip, 18,300 in total | [comparison.json.gz](../results/staged/comparison.json.gz) |
| Which one or two more common checks reduce total clear distance most? | The selected minimum list stays in place | [upgrades.json](../results/staged/upgrades.json) |
| What happens if pairs are selected repeatedly? | Same list and 25 more common checks | [batches.json](../results/staged/batches.json) |

## One order for all 26 allowances

The common list may have to stay in place as the private allowance shrinks. With a single order, each allowance gets the first few entries of that order. The routes and the personal questions may change. Compare this constraint with choosing the list independently for each allowance.

| Policy | Initial length with no personal questions | Worst extra count | Worst percentage increase |
|---|---:|---:|---:|
| [Fewest extra reports](../results/staged/nested/additive/) | 191 | 3 | 1/17, about 5.88% |
| [Smallest percentage](../results/staged/nested/ratio/) | 197 | 9 | 9/188, about 4.79% |

These are the only undominated pairs of worst-case costs. With an extra-count limit between three and eight the first policy is best for the percentage. At nine the second policy becomes possible. Each percentage compares against the separate optimum for the same allowance, omitting the final zero. The critical allowance for the first percentage is 13, where 18 reports replace 17. At 14 and above both policies achieve each separate optimum.

## Small checks and verification from archived data

Run from the project root. Use Python 3.11 or newer with the standard library and a C++17 compiler named `g++`. Bash examples use a new work directory. The Python checks run under optimization as well. The reference results are checked for equality. No external solver, API or network access is needed for replay.

```bash
set -e
WORK=$(mktemp -d)
nice -n 19 python3 -OB -m unittest discover -s tests -p 'test_staged_*.py'
nice -n 19 python3 -OB -m unittest discover -s tests -p 'test_upgrade*.py'
for test in profile upgrades
do
    nice -n 19 python3 -OB -m "checks.$test" > "$WORK/$test.json"
    cmp "$WORK/$test.json" "checks/results/$test.json"
done
nice -n 19 python3 -OB -m experiments.staged.panel
nice -n 19 python3 -OB -m experiments.staged.comparison
nice -n 19 python3 -OB -m experiments.staged_audit.upgrades
nice -n 19 python3 -OB -m experiments.staged_audit.batches
```

The last four commands rely on archived distance curves or scores. They re-evaluate the optima from those files. The next section also checks the underlying paths and prices against the map.

## Full map verification

Provide the two frozen road inputs `experiments/local/raw.txt` and `experiments/local/raw.json`. For a complete reproduction check the baseline as described in the [shared verification guide](../shared_audit/README.md). This matters for the 188-check optimum at allowance zero and for the identification of the other selected minimum lists. The earlier individual comparisons use [intervals.csv](../results/intervals.csv). The map runs below can build the approximately 116 MiB replacement index from scratch. To reuse a validated index, point `CACHE` at its directory.

```bash
set -e
WORK=$(mktemp -d)
CACHE="$WORK/index"
for audit in common nested replay upgrades batches
do
    nice -n 19 python3 -OB -m "experiments.staged_audit.$audit" \
        --cache "$CACHE" --out "$WORK/$audit"
done
```

Use disposable directories outside the results tree. These are large calculations. Allow hours on a single workstation. The common-list check took about five minutes with a warm index in one run. The six tables of all allowances took about 55 minutes in one run. Times depend on load and hardware. The two upgrade programs each compare separate C++ searches on every round. They save the resulting compressed score files in the scratch directory.

The [optional forward replay](../staged_audit/FORWARD.md) checks all 7,144 path price claims, including those at zero private allowance. It works from each source toward the target and uses the same verified replacement distances and file parser as the reverse calculation. It also checks the physical coverage of each saved path against that index.

## Inspecting certificates

* The `common` folder holds the prior routes, override schedules, chain prices and binary pricing proofs. The prior file puts destination before source in the sort order, with each row storing source first. Each override identifies the request directly. An interval is a triple of chain ID, zero-based first position in stored order and count. The fixed plans, the map and the index share these IDs. The checker expands late steps at their physical positions and checks the exact override distance and every answer. A retained prior route is usable when its own private price already fits.
* For a lower-bound leaf the split asks whether a witness path requires a particular level of the number of checks on a chain. All named leaves must survive. A minimum integer price for each contributing trip is checked by a reverse search with time, money, mandatory-chain mask and remaining waivers. Zero means no waivers. The archive can set the number of waivers per leaf. The proof in [Section 6 of the study](../../paper/staged.tex) explains the excess corrections and why physical incompatibilities do not invalidate a count lower bound.
* [nested.py](../staged_audit/nested.py) verifies both complete prefix schedules against the baseline, including 3,828 changed paths for each. Each ordering has an `upper0.json.gz` giving its entire list, with shorter prefixes in the following files. The two obstructions [additive](../results/staged/nested/additive.proof.gz) and [frontier](../results/staged/nested/frontier.proof.gz) contain 73 contradictions and a further test excluding levels from the longest list. The verifier prices entire prefixes across allowances. The second obstruction rules out every improvement on 18/17 starting with at most 196 common reports. See Section 10 of [the study](../../paper/staged.tex) for the derivation.
* Each `*.jsonl.gz` price curve stores source, destination, clear shortest distance and undominated pairs of extra count and guaranteed clear distance. The five rules are checked up to 20 extra reports per request. The 250 m all-allowances file additionally runs to direct distance.
* The full replay checks both reconstructed paths and exclusion of better paths. The frontiers carry no unverified solver labels. `forward.cpp` generates path witnesses. The separate [reverse search](../staged_audit/reverse.cpp) checks segment coverage and rules out improving the distance by even one centimetre through each plateau.
* [pool.py](pool.py) and the [direct dynamic program](../staged_audit/direct.py) compute pooled choices. The compressed [priority table](../results/staged/priority.csv.gz) covers each of the 61,920 total budgets at the 250 m rule with a limit of 20 per request. The tie counts refer to allocations of useful quantities, ignoring distinct routes and unproductive surplus checks. [comparison.py](comparison.py) checks all exchanges between tied optima by grouping equivalent choices and verifying the independent total counts.
* [upgrades.py](upgrades.py) aggregates positive gains and scores physical intervals. The [paired solver](../staged_audit/upgrades.py) compares forward and reverse records, recovers physical ties and verifies each selected purchase. Gains are for clear travel while preserving the original single-closure guarantee. The best pair is exact on its own starting list. Later steps of both repeated policies depend on earlier choices. No global 25-purchase optimum is claimed.

## Data

Roads © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/), via [Geofabrik](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf). Historical sites come from the [Hospitals_PR inventory](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/). See [input preparation](../roads/README.md) for limitations.
