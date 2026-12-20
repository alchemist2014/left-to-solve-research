# How much does the reach of a status report matter?

This is a follow-up to DEADLINES.md and BUDGETS.md. The one-segment and compressed-link models yielded very different check counts. They also differ in their physical failures and points of observation. This test changes only what one remote query can cover. It was designed after inspecting those two studies. Treat the comparisons as exploratory.

## Fixed inputs

Use the original Puerto Rico road map with its simplified static directions, 1,019,101 segment statuses and 61 site vertices. Include every ordered trip between distinct sites. Use integer centimetres and a distance limit of twice the informed shortest distance in each feasible world. There can be at most one closure. Disclose incident links on arrival at each vertex, including the source, for free. An interruption of one segment closes it in all permitted directions. No historical blockage indicators are used.

Use the chain map in the original study. Retain each site as a boundary even when it has degree two, strip nonterminal leaves, and stop chains at retained junctions. A route traverses a nonrepeating sequence of chain steps. The exact restrictions and reduction proof are in the companion paper. A chain here can join differently named ways. It need not coincide with any road authority's reporting practice.

## Compared reports

A check of an offered interval costs one and reports whether every segment in it is open, without delay or error. A negative answer permits routing around that chain. A check never spans two chains. The same physical segment may be checked on its own under every rule, including when its length exceeds the nominal range. The unrestricted rule permits any interval, including the entire chain. Its canonical report covers the required suffix only. The primary comparison is 250 m against individual segments. Also report 100 m, 500 m and the full chain. Individual-segment counts are available from the earlier study.

Measure the interval length by the sum of consecutive physical lengths along the chain, independently of road direction. For any step of a route, find the late suffix of raw positions at the actual prefix length. Charge its smallest interval cover. Use a canonical greedy choice from the first required position forward, stopping as late as allowed. For a given trip the minimum price must decrease weakly with the range. The arrival-only bound with the same reports is also a lower bound.

## Outputs and checks

Minimize worst-case checks, then clear distance. For each trip keep each improvement through 20 checks above the optimum. Compare fixed budgets of 0, 1, 2, 5, 10 and 20 and relative budgets with those increments. Report the number of feasible trips before giving averages conditional on feasibility. Assess changes in clear distance at fixed budget on the same trips. Compare trip counts, sums of individual worst-case prices, nearest-rank quantiles and means of clear distance divided by informed clear distance. Use recovery tests inside the raw chain even when checking the entire chain is permitted.

Check greedy answers against exhaustive small covers and direct single-segment deletions. Test equality at the length cap, overlong singleton segments, mixed directions and compulsory chains. Verify every route's distance, direction, ordered queries and objective coordinates. Compare with a separate optimizer using another ordering of labels. Check monotonicity in the report range for every common budget. Relative budgets move with the minimum and need no such monotonicity.

This hypothetical information service measures the sensitivity to how observations are grouped. No availability, reliability, response time or road safety is established.
