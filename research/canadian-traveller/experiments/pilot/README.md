# Pricing pilot archive

This archive records the exploratory stage that led to [the follow-up protocol](../FEWER_CHECKS.md). It covers the pooled 50 m assignment only, with 60 origins for each of ten destinations. The protocol names those destinations and specifies the held-out group. No numerical threshold for action was fitted or validated. A small number of queries does not show a route was short or safe.

The single C++ pilot simulator tested 49 combinations per map. Twenty CSV fragments are combined in `pilot.csv.gz` with two new columns indicating sweep and map, standardized integer formatting and LF line endings. The manifest gives the original fragment hashes and the combined file hash. The table `summary.csv` is recomputed from these 58,800 records by `experiments.fewer_report.pilot_table()`. It lists nearest-rank 95th percentiles, medians averaging the central two counts, total hits and total fallbacks. A hit is a remote query disclosing a closure. Each visit counts one step index at which there was a query. Settled vertices and search attempts are retained in the raw columns pops and searches. The original indices s and t identify sites in the compressed coordinate system even for the original-segment trials.

All scores start at physical length. The pilot modifiers below apply only to planning. In this document I denotes a one-way step whose head is not the immediate postdominator of its tail. C denotes the step using a physical link mandatory for reaching the destination from that tail. Both tests use the current optimistic graph. The large priority weight is one more than the sum of map lengths in centimetres. All arms retain the rules for certifying arrival in [GUARANTEES.md](../GUARANTEES.md).

| Sweep | Codes | Change to planning cost | Witness limits |
|---|---|---|---|
| base | 4, 5 | No change, or 1,000 m per I | 128, 4,096, 65,536 |
| base | 7, 8, 9 | Large priority weight for each I, C, or both indicators counted separately | Same three limits |
| base | 10, 11 | 1,000 m per I plus respectively 100 m per C or four times the C length | Same three limits |
| grid | 12 through 23 | Each of 0, 125, 250, 500 m per I combined with 50, 100, 250 m per C in that order, varying C fastest | 65,536 |
| flat | 24 through 31 | Each one-way step adds respectively 25, 50, 75, 100, 125, 250, 500 or 1,000 m | 65,536 |
| len | 24 through 31 | Each one-way length is multiplied by respectively 2, 3, 4, 8, 16, 32, 64 or 128 | 65,536 |

The grid followed early base outcomes. The flat and length sweeps tested simpler modifications after inspecting the earlier results. The follow-up selected two widely separated flat costs, three length multipliers and two search-only controls. Its replay checks all 8,400 selected pilot outcomes against both previous costs and information counts. The remaining exploratory combinations are provided as descriptive records from a single implementation. The main release implements the seven follow-up rules. It does not rerun all rejected combinations.

Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) via Geofabrik under [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/). See the [source record](../roads/README.md) for the two HydroShare inputs and historical limitations.
