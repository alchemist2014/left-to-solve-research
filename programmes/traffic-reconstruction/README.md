# Which trip totals do road sensors determine?

Research note, December 1, 2026.

Fix an origin or group of origins A and a destination or group of destinations B. The object is the integer count T of trips starting in A and ending in B over a given observation window. A total is identifiable if all admissible reconstructions of the observations give it the same value. The results below assume known trip entry and exit counts at the specified boundary ports. Trips that cross the observation window need corresponding boundary ports. The model supplies neither a probability distribution on routes nor a preference for particular routes.

The original question asks for explanations of time-indexed road counts and a way to select plausible routes. Its answers already describe path-incidence constraints, timing assumptions and maximum entropy. The upstream Lean proposal specifies segment occupancies, allowed continuations and a bounded exhaustive generator with freely chosen trip starts and ends. Its proposed theorem is about completeness of enumeration. Our endpoint assumptions and question differ. [MathOverflow question and answers](https://mathoverflow.net/questions/220736) · [Left to Solve record](https://lefttosolve.com/p/mo-220736) · [Upstream statement PR](https://github.com/lefttosolve2/open-math-agents/pull/169204)

## 1. When movements are fully counted

Use an acyclic time-expanded directed graph. Give each allowed movement arc its exact vehicle count f(e), a nonnegative integer. Time strictly increases on inter-event arcs; a spatial road may appear repeatedly at different times. The internal vertices conserve flow. Add dedicated boundary vertices so that origins only supply vehicles and destinations only receive them. The boundary arcs record the known entries and exits. Assume that any incoming trip can continue on any outgoing arc at an internal vertex. Where restrictions depend on approach or history, the graph must encode those restrictions and the counts on the resulting arcs must be known for this theorem to apply. An explanation partitions the counts into unit source-to-sink trips.

**Reachability test.** Discard zero-count arcs. T is ambiguous exactly when there is a vertex v satisfying both conditions:

1. Some origin in A and some origin outside A can reach v.
2. From v one can reach both a destination in B and a destination outside B.

Counting a zero-length path at its own endpoint is allowed. Propagate two Boolean flags in topological order for condition 1 and two in reverse order for condition 2. For one query this takes O(V+E) time, independent of the number of vehicles. For the entire OD matrix, ambiguity of at least one entry is equivalent to a vertex reachable from two distinct origin labels and able to reach two distinct destination labels.

**Sharp bounds.** Let S be the total traffic injected at origins in A. Write F(A,D) for the maximum flow from A to destination set D with capacity f(e) on each arc; attach a supersource and supersink using the observed boundary totals as capacities. Then

    minimum T = S − F(A, destinations outside B)
    maximum T = F(A,B).

Every integer between these limits is achievable. A max flow and a cut of the same capacity certify either extremum, using the complementary destination set for the minimum. To recover an actual extremal explanation, subtract the integral maximizing flow from the measurements, then decompose that flow and the remainder into unit paths. Once the maximizing flow is subtracted, the remainder cannot contain another A-to-D path of positive capacity. Conversely, the A-to-D trips in any explanation form a feasible flow of that value. This proves both formulas by integral max flow. With real-valued path weights the same bounds apply.

**Why the interval has no gaps.** Give each counted unit on each arc a temporary label. At each internal vertex a route decomposition is a bijection of its incoming and outgoing units, and conversely any choice of those bijections gives trips because time runs forward. Two systems of bijections can be connected by transpositions, one vertex at a time. Each transposition exchanges two trip suffixes and changes T by at most one. A sequence from a minimizing explanation to a maximizing one visits every intermediate integer. Dropping the temporary labels preserves each trip total.

**Why the reachability test is sufficient and necessary.** A suffix exchange changes T only when its two prefixes have opposite origin-group labels and its two suffixes have opposite destination-group labels. If no vertex has both kinds of mixing, all decompositions have the same T.

Conversely, suppose v has both kinds. Choose a positive-arc prefix from each origin group to v, and a positive-arc suffix from v to each destination group. Concatenate them in the pairing A-to-B and outside-to-outside. Subtract a half-unit on each of these two paths from the observations. Even if they share an arc of count one this fits. The residual nonnegative flow is conserved at internal vertices and decomposes into fractional trips. Holding that residual decomposition fixed, put back the two half-units with the suffixes crossed instead. This produces two fractional explanations with identical observations and T differing by one half. Both values lie between the integer extrema just proved, so the two integer extrema must differ. This argument also covers a count-one bottleneck where two whole vehicles cannot pass side by side.

**Example.** Three trips enter junction J from A and two from B. Four leave for X and one for Y. A separate direct movement A-to-Z has count one. The exact ranges for A-to-X, A-to-Y and A-to-Z are respectively 2 to 3, 0 to 1 and 1. In this example the measurements determine the Z total and leave the X/Y split ambiguous. Bounds on different cells are marginal bounds; arbitrary combinations of cellwise extremes need not be simultaneously feasible.

## 2. When sensors count segment occupancies and turns are unknown

Let n(v) be the observed occupancy of a road-time cell, b(v) the number of trips entering the system there and d(v) the number ending there, with known origin and destination labels on these boundary counts. A trip occupies consecutive time slices and may take any permitted transition between successive cells. A stay on a segment is a transition to its copy in the next time layer. A trip may start and end in the same cell.

For each consecutive pair of layers, enumerate nonnegative integer transition tables. Their row sums are n(v)−d(v), their column sums n(w)−b(w), and forbidden moves have zero entries. The first layer must have b=n and the last must have d=n. Each choice of one table per interface gives a conserved, fully counted graph when the entry and exit arcs are added. Every reconstruction yields those tables; every such graph decomposes into trips realizing the original occupancies. There are no additional cross-interface constraints under the stated model. Compute the interval from Section 1 for each choice, take their union, and combine overlapping or adjacent integer intervals. An empty union detects inconsistency. A singleton gives the forced total. The enumeration can be exponential and is intended as an exact small-instance method.

**Arbitrarily large gaps.** Use two time slices with 2k entrance cells and 2k exit cells indexed cyclically from 0. Each carries r vehicles, where k,r≥1. All trips start in the first slice and end in the second. Entrance i may move only to exit i or exit i+1 modulo 2k. Label the even entrances as origin A and even exits as destination X, with the others assigned a second origin and destination. Let x_i be the number taking the straight movement i-to-i. The exit-i count forces x_i + (r−x_{i−1}) = r, hence every x_i has the same integer value x. Exactly kx vehicles travel from A to X. Every x from zero to r gives a feasible table, so the attainable totals are exactly

    0, k, 2k, …, rk.

For four entrances and one vehicle each, A-to-X can be 0 or 2; it cannot be 1. Reporting the entire numeric interval from minimum to maximum would admit a physically impossible demand figure. The example uses identical observations and endpoint margins in every reconstruction.

## Checks, credit and remaining scope

The first checker enumerates all path multisets up to four trips on a two-origin/two-destination family and up to three trips on a three-origin/three-destination family. In both, a trip may go directly, via either internal vertex, or via both in order. It groups the multisets by their exact arc counts, independently of the max-flow and reachability algorithms. Across 13,984 path multisets and 10,164 observed count vectors, all 100,659 queried attainable sets agreed exactly with the predicted intervals and all ambiguity flags agreed. Queries include single cells, selected groups, the empty origin group and the full network. [Analyzer](od_bounds.py) · [Independent enumeration](check_od.py)

The second checker permits every contiguous trip in a three-time-slice, two-lane network. It groups all 2,300 multisets of at most three trips by occupancy and boundary data; across the resulting 1,635 datasets the full attainable sets matched transition-table enumeration. It additionally checks the cyclic gap family for k=1 through 6 and r=1 through 3, and an inconsistent dataset. [Occupancy algorithm](occupancies.py) · [Independent enumeration](check_occupancies.py)

Codex derived the arguments and implemented the checkers under the principal's direction. Integral max flow, path decomposition, transportation-table moves and the observation that link counts alone can underdetermine trip tables are established ideas. Earlier work studies statistical OD identifiability, route estimation and subpaths common to all flow decompositions. This note makes no priority claim for the reachability criterion, bounds, or cycle example. The proofs are written and computationally checked over the specified ranges. A scalable method for exact attainable sets from partial sensor coverage or unknown endpoint counts, and validation with field data, remain outside this analysis. [Hazelton on OD estimation](https://www.sciencedirect.com/science/article/abs/pii/S0191261599000375) · [Feasible OD matrices and sensor data](https://www.sciencedirect.com/science/article/pii/S0968090X17302474) · [Khan et al. on flow decompositions](https://arxiv.org/abs/2201.10372)
