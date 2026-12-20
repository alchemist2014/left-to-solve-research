# A common list of road reports

[Study protocol](../SHARED.md) · [Mathematical argument](../../paper/shared.tex) · [Results](../results/shared/summary.json) · [Separate checker](../shared_audit/README.md)

The price is the number of questions the service has to answer. Each trip is guaranteed a walk of length at most twice the informed distance in the same world. Every still-feasible single-segment failure counts separately for that trip. Reports are immediate and accurate, and all roads except the failed segment keep their static model permissions. These assumptions limit the study to offline comparisons.

## Repeat the result

Run from the project root with Python 3.11 or newer and `g++` supporting C++17. The replay uses no solver or network. It requires both frozen road files `experiments/local/raw.{json,txt}` and the two earlier per-trip archives in `experiments/local/budgets-original` and `experiments/local/intervals`. Only the baseline comparison requires these archives. The [separate checker](../shared_audit/README.md) gives individual commands for each check.

```bash
set -e
work=$(mktemp -d)
nice -n 19 python3 -B -m experiments.shared.report --out "$work"
for file in reports.csv trips.csv summary.json
do
    cmp "experiments/results/shared/$file" "$work/$file"
done
```

Allow space for a disposable replacement index of about 116 MiB plus the chain export and receipts. A repeat run can specify `--cache "$work/cache"` and `--map "$work/map.txt"`. The summary pins source, input, index and proof digests. An edit to the checker can therefore change its receipt even with identical distance tables. A prior index with changed metadata must be rebuilt in a fresh folder.

## Read the tables

| Information unit | Separately | Unique intervals | Regrouped on those routes | Certified shared minimum | Mean extra km on clear roads for the selected minimum list |
|---|---:|---:|---:|---:|---:|
| One segment | 8,018 | 747 | 747 | 533 | 13.52 |
| 100 m | 5,586 | 469 | 449 | 304 | 13.22 |
| 250 m | 3,828 | 349 | 324 | 188 | 13.29 |
| 500 m | 3,461 | 287 | 255 | 156 | 13.39 |
| Uncapped interval | 3,283 | 290 | 244 | 133 | 13.60 |

The shared minimum is over all possible lists and strategies. Clear distance is minimized separately for each trip once its list is fixed. Lists with the same count can give different distances. A check can cover contiguous positions on one chain. A singleton is always permitted. The option called `full` removes the length cap. An interval need not use its entire chain.

* [trips.csv](../results/shared/trips.csv) has 58,560 records, 3,660 trips per list including no checks, the five deduplicated lists, the five regrouped lists and the five selected optima. Site keys identify the frozen sample. Distances are integer centimetres. A negative clear cost indicates that the list cannot give a guarantee. This occurs for 1,502 pairs with no checks.
* [reports.csv](../results/shared/reports.csv) has 1,314 rows. Each names the rule, the chain, a zero-based starting position in stored order and the number of consecutive segments. One physical report covers both directions.
* The compressed JSON proofs use the formats in the checker guide. Each plan includes a route for every feasible trip. In each lower certificate the price claims range over all routes meeting the clear limit. The split in the 100 m certificate treats both possible coverage states of the last two positions of arc 119707. Both branches round up to 304.

## How the search was done

The search library is provided for further experiments. Numerical discovery used SciPy for sparse linear programs and integer optimization. Optimizer choices and ties can change the intermediate paths. The archived certificates make the final result reproducible without repeating that search.

1. `model.py` encodes directed arcs and physical coverage. `oracle.cpp` serves fixed-list searches, path validation and pricing over pipes. `search.Pool` holds per-destination caches. `baseline.py` recovers the earlier choices.
2. `panel.catalogue` translates prior paths into sparse suffix requirements. `columns.Program` builds the restricted model. `panel.recover` adds unserved pairs until a purchase covers the catalogue, allowing independently found routes. `panel.panel` recomputes shortest guaranteed paths on the whole graph.
3. `columns.pricing` and `columns.complete` add paths using integer prices derived from dual weights. `columns.clip` adjusts overcharged chains and recomputes the affected minima. `split.branch` encourages different dual prices in two branches. The alternative disjunction approach in `master.py` and `search.discover` is unnecessary for the proofs.
4. The separate implementations under `shared_audit` recompute replacement distances, replay actual segment positions, reverse the direction of the minimum-price search and check the signed chain corrections.

The historical map is derived from © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) under ODbL 1.0. See [data preparation](../roads/README.md) for the snapshot, sources and limitations.
