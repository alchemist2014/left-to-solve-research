# Spending a few more status checks to shorten clear trips

The one-closure study found a cost to minimizing remote checks. On the compressed graph the mean clear trip grew by 20.5% at a factor of two. This exploratory follow-up uses that factor, the original road segments as the primary comparison and the compressed graph as a sensitivity check. The compressed results and part of the original study were available before designing this analysis.

## Design

Retain the same perfect incident observations and the same source-reachability promise as DEADLINES.md. Every clear or feasible single-closure world must still cost at most twice that world's fully informed distance. Nobody knows which world will occur. We measure the tradeoff between the worst number of remote checks and the distance travelled if all roads are clear. This is a proxy for routine travel, with no estimate of how often a disruption occurs.

For each of the 3,660 ordered site pairs, first find the minimum number of individual checks required for the guarantee. Allow another 0, 1, 2, 5, 10 or 20 checks above that number. Each time minimize clear distance, breaking ties by checks. Use 5 additional checks as the central comparison. Also describe fixed budgets of 0, 1, 2, 5, 10 and 20 total checks. Count infeasible trips separately. Report clear distances for that feasible subset only. Compare against the minimum-check route on the very same pairs. For each point record the number of checks actually required by the returned plan. A check here is one exact link-status observation and has no associated delay.

## Verification

Recompute the nondominated distance and charge pairs from the minimum through the minimum plus 20. Keep one route witness per change. Use exact integer costs and distances. Validate improvement order and the minimum against the preceding single-closure experiment. Compare both tie-breaking objectives with a separate implementation. Check against exhaustive small instances with direct segment deletions. The original map uses exact reversal distances and individual segment checks. Extra anchors near reports appear only in the separate compressed sensitivity test.

Report means of per-pair distance ratios, mean extra kilometres, nearest-rank 95th percentiles and counts where the new route is shorter or as short as the clear optimum. An average improvement can coexist with expensive worst cases. These comparisons say nothing about a specific trip's safety, real information availability, multiple closures or travel time.
