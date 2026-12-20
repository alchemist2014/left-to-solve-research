# Puerto Rico routing study

Draft protocol fixed on 19 December 2026 after inspecting data coverage and before comparing policies. This is an offline benchmark of distance in a mathematical model. It cannot reconstruct traffic, certify that roads or hospitals were open, or guide travel.

## Population and data

Use all ordered pairs of distinct vertices in the [frozen hospital panel](roads/README.md). Deduplicate the two sites at a common vertex. This gives 61 × 60 = 3,660 equally weighted journeys per scenario. Endpoints represent facilities. The test does not estimate demand, response times, survival or other clinical outcomes.

The primary test pools the closest segment within 50 m of each [FEMA report](https://www.hydroshare.org/resource/76502ab28c5744f98e2bbad5155e39c7/) over five UTC dates. All matched segments close in both directions for the whole simulated journey. All unselected segments are assumed open. Report coordinates do not resolve which lane, direction or road was blocked. The January 2018 map postdates the September 2017 reports. See the [hospital inventory](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/) and coverage notes in the road documentation. Road data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright) under [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/), via [Geofabrik](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf).

Sensitivity tests use pooled 25 m, pooled 100 m, separate UTC dates at 50 m and a clear-roads control. Two additional 50 m tests drop ambiguous reports or reassign each to the nearest distinct OSM way within 50 m if available. Keep graph, endpoints and tie breaks fixed. Count unreachable pairs separately. For a diagnostic compute the optimum with simplified direction flags enforced. These omit turn restrictions and other real-world constraints. The theorem requires reversible edges and applies only to the undirected graph.

## Comparisons

* The offline reference is the shortest surviving distance in centimetres.
* Restart returns to the source after each blockage and tries a new shortest route.
* Replan follows a shortest remaining route from the stopped vertex.
* Bridge uses the quarter-radius strategy with public upper bound 88 for all scenarios.
* Guarded starts on a shortest path. It replans while distance already travelled plus proposed remaining length is at most (1 + 5f/6) times the current optimistic source-to-target distance, for f failures processed. On exceeding the limit, retrace the open walk to the source and run Bridge after deleting known failures and reducing the budget. If all failures are known, take the shortest completion.

All policies process the attempted edge's status only at its departure endpoint. Use 16 fixed SplitMix64 replicates per randomized policy, paired by source, target and replicate across scenarios. Use the first eight bytes, big-endian, of SHA-256 of ASCII text `ctp-pr-v1/s/t/j` with dense source and target IDs and zero-based replicate j. Pseudorandom simulation is distinct from the fair-bit theorem.

## Outcomes

Divide walked distance by the surviving optimum. Average over replicates within each pair first. Report the mean, median, 95th percentile and maximum of those pair ratios, plus the worst individual replicate. Quantiles use nearest ranks. Also examine pairs whose initial deterministic path hits a blockage and pairs with increased optimum length. Count switches, paired wins, ties, losses, mean excess distance and walks using a direction prohibited by the simplified direction flags. Replicate variability is conditional on this dataset. These journeys and scenarios are dependent. Keep all negative comparisons. No parameter is fitted to outcome data.

## Added after the first destination pilot

Many walks in the undirected pilot used a direction that the map flags as restricted. A second analysis therefore keeps only compressed edges whose **entire chain** permits traversal in both directions by the recorded flags. Leave all hospital vertices in place, even if isolated. Remove closures on dropped edges without snapping them to another road. Re-evaluate every scenario, using the same ordered pairs, seeds, nominal upper bound and policies. Treat this as a sensitivity check added after inspecting the pilot. Its disconnected pairs do not prove historical isolation. This narrower graph omits valid one-way travel, and bidirectional tags alone do not establish real access.

## Directed diagnostic added after the undirected comparison

Because the primary experiment often used edges against recorded directions, run local replanning on the full graph with the one-way flags enforced. Use the same scenario definitions and endpoints. A reported segment is closed in every permitted direction. In one version process only attempted edges. In the second process every incident blockage on arrival, including at the source. After any discovery, compute a new optimistic directed shortest route. Stop if the traveller can no longer reach the target. Count those walks as stranded, including them in the denominator of the failure rate, and give cost ratios only for completions. Keep cases with no route at the outset separate. This diagnostic lies outside the reversible-edge theorem.

## Further directed comparison after identifying stranded journeys

The initial 50 m directed test stranded 733 of 3,660 trips. This motivated the following exploratory policies, specified before running them. They use the same frozen graph, endpoints, closure assignments, incident disclosure and distances. No map of historical report locations is supplied to the policy. The graph itself preserves nodes near candidate closures, so the spacing of vertices and any count of physical edges can depend on the reports. This can affect the results. A separate check will address this issue.

Call a directed step critical at its tail when every current route from its tail to the destination must use its physical edge. A two-way edge has a single status. Recompute after each newly learned blockage. Compare three route objectives, with distances in centimetres and ties resolved by the same shortest-tree convention.

* Shortest minimizes distance.
* Penalty adds one kilometre to the objective for each step critical at its tail. Use this as a sensitivity check on the distance tradeoff. The kilometre is a scaling choice, with no implied time or price.
* Fewest minimizes the number of those steps first, then distance.

Run each objective twice. Local access processes only incident statuses. Advance access also allows a hypothetical true status check for one unobserved physical edge at a time. Before a move, inspect newly unavoidable edges in path order, from nearest toward the destination. Stop at the first obstruction and replan. Never recheck a known status. After a discovery recompute using the entire known blocked set. The experiment has multiple possible closures, so keep checking even after one is found. This advance information is assumed instantaneous and reliable. No such feed is claimed to exist.

Report stranded counts, completed-trip ratios, distance on jointly completed trips, status checks and the number of locations where checks were requested. Retain the clear control and all scenarios. Relate these tests to the one-failure theorem separately. Count a check on one compressed link as a single query. The unit is a modeling choice. This comparison is exploratory, with no assumption that the incident-only and advance arms have equal access to information.

## Length-weighted exposure control

The per-link penalty can depend on how a road is split into links. After measuring the six compressed arms, and before running any length-weighted comparison, add three incident-only exploratory objectives. Add a quarter, one, or four times the length of each critical step to that step's planning weight. Keep the rest of the protocol unchanged, including the conventional tie order, and charge the actual distance travelled. Use all 11 scenarios on both graph versions. Cross-check Python and C++ on the compressed graph and repeat the offline reachability audit for the original segments.

In the one-closure model, weighting eligible failed links by their lengths corresponds to a hypothetical uniformly chosen point on the eligible roads. The scored quantity is distance along the clear path plus a multiple of vulnerable length. This hypothetical distribution does not model hurricane exposure. Report all three settings including any failures, without selecting a setting based on the results.
