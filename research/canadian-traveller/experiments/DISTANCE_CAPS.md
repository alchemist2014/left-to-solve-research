# Limiting detours with an unknown number of closures

This study follows the pricing experiment. Every destination has already been examined under earlier strategies. All choices here are exploratory. Use all 3,660 ordered trips in each of the eleven assignments on both maps, the observations and physical costs of GUARANTEES.md and the planning scores of FEWER_CHECKS.md.

## Comparisons frozen before the runs

| Code | Name | Hard cap g | Planning limit r | One-way multipliers |
|---:|---|---:|---:|---|
| 0 | flexible | none | 1.25 | all |
| 1 | cap125 | 1.25 | 1.25 | all |
| 2 | cap150 | 1.5 | 1.25 | all |
| 3 | cap200 | 2 | 1.25 | all |
| 4 | cap300 | 3 | 1.25 | all |
| 5 | cap350 | 3.5 | 1.25 | all |
| 6 | tight | 2 | 1.15 | all |
| 7 | loose | 2 | 1.35 | all |
| 8 | basic | 2 | 1.25 | 1 only |

The main comparison uses cap200 against flexible, basic, the previous double allowance and full verification on original segments in the pooled 50 m assignment. Compare the other hard limits and planning filters. Inspect the long detour between compressed identifiers 49528 and 17512.

## Rule

Let h(x) be optimistic distance to t. Restrict calculations to vertices with finite h. Start a shortest-path search from s and t on an auxiliary graph. Add a zero-cost arc from x to its immediate postdominator toward t. For each verified open arc x to y of length w add the reverse arc of weight w+h(y)−h(x). Denote these labels by delta. Update them after positive observations and rebuild after any failure.

A step to v bringing total spend to C is permitted if delta(v) is finite and C+h(v)+delta(v) is at most g h(s). With no g require only finiteness. At launch after initial observations, and again on each discovery of closures, use the largest multiplier in {1,2,3,8,16} for which the shortest scored route has physical length at most r h(u) from the current u, and total length including past spend at most g h(s) if g is set. Multiply only on one-way links. Freeze this tree until another closure is discovered. A planning limit r alone cannot guarantee this ratio at arrival.

If the direct test fails, search from v for a path of length d to x satisfying the test with spend C+d. Keep a single best label per vertex, minimizing unknown links, then distance, with settlement ties in vertex order. Prune any extension if h is infinite or the new spend plus h exceeds the hard limit. Allow 65,536 nonstale extractions, counting the source. This is a heuristic. A shorter prefix requiring more queries might produce a better overall result.

Also find the first qualifying prefix from v along the planned tree. Choose the smaller pair (unknown count, distance), keeping the search result on ties. Use the planned prefix on cutoff. It exists because t qualifies along the tree. Verify unknown links in order. On the first failure stay put and replan. On success take only the proposed step.

## Audit

Report mean, nearest-rank 95th percentile and maximum of paid checks and individual distance ratios. Count zero-check trips, visits requiring checks, closures learned locally and by query, trips requiring more checks than full verification, selected multipliers, searches, cutoffs, use of planned prefixes and worst cases.

Validate every trace against known endpoints, observations, physical directions, costs and independent terminal distances. Compare Python and C++ movement and timed query digests and counters on the compressed map. Use C++ for original roads. Reuse a trace only on the same map, rule and ordered pair when every local and remote observation is identical. Preserve the earlier archives and keep input and result hashes. Reject missing outcomes, stranding or any excess over the hard bound. Separately check small networks by enumerating still possible worlds before each move.

Queries are truthful and instantaneous in this model. Their counts depend on map segmentation. They do not estimate dispatch workload, sensor coverage, safety or actual travel times.
