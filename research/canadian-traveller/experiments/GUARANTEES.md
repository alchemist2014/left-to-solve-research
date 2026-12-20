# Further study of guaranteed arrival

This exploratory protocol follows the initial directed results. It was specified before running these seven arms on either map. Keep all 61 sites, all 11 scenarios, the original lengths and the same free incident observations. Any additional query returns an exact status for one physical link at no simulated distance or delay. No policy receives the closure count, locations or the bound 88. The initial connectivity promise is the only restriction on consistent closures. These are information requirements in an offline experiment. No source of live confirmations is assumed to exist.

## Proposed comparisons

| Mode | Name | Planning and extra observations | Distance guarantee |
|---:|---|---|---|
| 0 | whole | Check the entire optimistic route before departure | Optimum |
| 1 | optimal | Verify to the next unavoidable vertex | Optimum |
| 2 | quarter | Let a verified return route spend up to a quarter of the initial optimistic distance in total | At most 1.25 times optimum |
| 3 | double | Allow one initial optimistic distance for returns | At most twice optimum |
| 4 | safe | Certify reachable alternatives before each shortest step | Arrival |
| 5 | cautious | Use the same certification with a surcharge on one-way choices | Arrival |
| 6 | local | Use the same surcharge without remote observations | No assurance |

The term quarter here describes an upper bound on excess distance. It is independent of the earlier experiment adding a quarter of the length of critical links to a planning score. A return route is an option, which need not actually be travelled. All travel is scored using the physical distances.

## Exact procedure to reproduce

Each trip starts with no known links. At every visited vertex except the destination learn every incident status. A new closure invalidates the current optimistic tree. Compute a reverse shortest tree with a min-heap on (distance, vertex ID), strict improvements, and adjacency lists in physical link ID order. Let parent[u] be the immediate dominator toward t of reachable u, with parent[t]=t. Treat an arc as reversible only when the same physical link also permits the return. Modes 5 and 6 add 100,000 cm to the weight of each nonreversible step u to v with v different from parent[u]. This is a sensitivity choice. The planning surcharge is never charged to distance. All other modes use plain length. Every remote check skips already observed links. On a negative answer stay put and recompute immediately.

**Mode 0.** Verify every unknown link of the current shortest route from the traveller to t in travel order. If all are clear, execute that full route. During execution still read incident statuses. Any new failure away from that verified route cannot improve it.

**Modes 1, 2, 3.** After initial incident observations set an integer budget equal to 0, floor(d/4), or d, respectively. Here d is the optimistic shortest distance at the source in integer units. Never replenish it. At u let the first step of the shortest tree have length w and lead to v. Let y=parent[u]. If v=y just move. Otherwise, if the budget exceeds w, try to find a path from v to u, using the bounded search below. An observed-open reverse of the very same link is tried immediately if it fits with cost 2w. Ignore a found return path Q when w+length(Q) would exceed the remaining budget. If an eligible return exists, check its unknown links in order. If it is all clear, debit w+length(Q), take just u to v, then start the next decision. If no return qualifies, verify the shortest tree segment u to y in order and take that entire segment on success, at zero debit. During this segment continue reading incident statuses but defer replanning until reaching y. The verified segment is optimal to that unavoidable vertex in every consistent completion. After a remote discovery replan with no debit or movement. A negative answer to a return check always forces replanning, even if the originally intended step itself is unchanged.

**Modes 4 and 5.** Retain a set of marked vertices for the trip. Seed it with s and t. At each decision close this set under two rules in the current optimistic graph. Add the immediate dominator of a marked vertex. Also add every predecessor by a verified open arc of a marked vertex. All marked vertices have guaranteed access to t. Check a proposed move u to v by the following rule. If v is marked, take the move. Otherwise search from v to any marked vertex by the bounded search below. If no path is returned, take as the witness the segment along the current planning tree from v until its first marked vertex, possibly t. Query the unknown links of the witness in order. If they all succeed, execute just u to v. Refresh marks at the next decision, including after a failed check.

**Mode 6.** Recompute the same planning tree as mode 5 after learning any closure, take its first step and repeat. Stop as stranded when no continuation exists. All other arms must reach the target on every initially feasible trip.

**Bounded search.** Use Dijkstra from v with lexicographic labels (number of unknown arcs, length in cm), heap ties by vertex ID. Never relax an observed failure. Accept the first target settled among at most 128 nonstale extractions, including the source. Each vertex has one best label, replaced on strict improvement only. Scan outgoing arcs by physical link ID. This search is a way to find a short certificate with few queries. Exhausting the limit affects which certificate is used and cannot void the guarantee.

## Measurements and checks

Report the number reaching t, the distance relative to the informed optimum, checks per trip, zero-check trips, checks that disclose closures, and where possible the number of separate query stops. Distinguish real queries from free local observations. Examine tails as well as means. The two maps have different units of remote verification. Distinguish additional information from distance savings. Retain every arm, including negative results. Use independent tests on small networks, Python and C++ comparisons, and per-walk verification of query chronology, directions and travel costs. Record checks by the number of steps completed at query time and the physical link. Verify all claimed bounds with exact integers. The test makes no claim about outages, real travel, health outcomes or operational use.
