# Can a trip be made at all?

A route guarantee usually assumes a surviving path. This study asks which information is needed to check that assumption before anybody moves. The questions must decide every requested pair, even after closures that separate large parts of the network.

The [original design](../ACCESS.md) comes before the new measurements. We added the [round comparison](../ROUNDS.md) after learning the fixed and fully adaptive counts. This note covers the classification part only. The joint optimization of classification and guaranteed travel in the original design remains separate. The travel-only result in [shared](../shared/README.md) assumes feasibility for the trip in question.

## Reading the numbers

In the [historical model](../../DATA.md), 422 of 3,660 ordered trips remain possible after every single physical segment loss. Only 12 survive every set of up to two losses. We are counting possible mathematical failures, with no probability assigned. These figures give no estimate of the frequency, timing or severity of actual emergencies.

A report checks whether a specified interval of one chain is entirely open. A single segment is always legal, including one longer than the nominal limit. Closures are fixed, reports are truthful and there are no delays. A batch costs its full size even when one of the answers would make the remainder unnecessary.

| Unit | One closure, fixed | Two, fixed | Two, two batches | Two, three batches | Two, unrestricted | First number of batches attaining unrestricted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Segment | 220 | 1,150 | 511 | 478 | 475 | 4 |
| 100 m | 102 | 569 | 252 | 237 | 237 | 3 |
| 250 m | 74 | 360 | 182 | 175 | 175 | 3 |
| 500 m | 69 | 298 | 162 | 160 | 160 | 3 |
| Uncapped | 69 | 275 | 156 | 155 | 155 | 3 |

Each entry is the minimum worst-case number of reports. “Two” permits zero, one or two closures. No site contributes local observations to these results. For comparison, when every traveller learns the statuses incident to their own origin for free, the respective fixed costs are 212, 97, 69, 65, 65 under one possible failure and 1,141, 563, 354, 293, 270 under two. Nothing here determines a route or a travel time.

## How the proof works

### Reduce to the relevant cuts

No terminal is internal to a contracted chain. A simple trip can only use a chain by crossing it completely in a permitted direction. Losing any segment disables that crossing in both directions. Thus two failures on the same chain have the same effect on reachability as one. A deleted branch that met the rest of the map in only one place and contained no site can never give a bypass.

For each chain $e$, let $A_e$ be the requests lost by its deletion alone. Let $B_{ef}$ contain the requests lost by deleting both distinct chains $e,f$ but by neither deletion alone. A chain can have a nonempty single label and a nonempty double label for different requests. The answer after two chain losses is the union of the two single labels and the double label. This accounts for every initially connected request. Already disconnected requests would have constant answers.

The [enumerator](cuts.cpp) first sends one unit of flow for the request. Use the signed net flow of each physical chain with the permitted capacities in its two directions. Each outgoing cut counts a crossing chain at most once. A path step is mandatory exactly when its tail cannot reach its head in the residual network. Indeed the reachable set of that tail then contains the source by reverse path steps, excludes the destination for the same reason, and has no outgoing residual step. Conversely a cut of value one gives such a separation.

Raise the capacity of just the mandatory chains for this request to three. Every cut has capacity at least two. A minimal double loss corresponds to a cut of capacity two in this new network. Take the source side reachable after both losses. Both chains have to cross outwards or one deletion would suffice. Conversely each cut of capacity two uses two distinct ordinary chains and neither alone disconnects the pair.

Send two units, discard circulation, and rebuild the residual graph of the resulting two simple paths. In a capacity-two cut, exactly one forward crossing per path uses up the capacity. There is no reverse flow across that cut. Conversely, choose one ordinary step on each path. If neither tail reaches either head in the residual graph, the residual closure of the two tails contains the source and omits the destination and both heads. This certifies the cut. Along a path the reachable indices form a prefix because each path step can be reversed in the residual graph. Compute the greatest index reachable on each path by seeding reverse searches from last to first. The cross-path ranks are monotone, so two advancing pointers enumerate the eligible partners after rejecting steps whose tails reach their own heads. The scan is linear in the graph size plus output. The program also sorts the results.

This use of residual closure is related to [Picard and Queyranne on minimum cuts](https://publications.polymtl.ca/5993/1/EP-R-79-15_Picard.pdf). See also [Teslenko and Dubrova on double dominators](https://arxiv.org/abs/1503.04994). The [second implementation](../access_audit/cuts.cpp) uses dominators and strongly connected components. Any ordered loss must destroy access from or to a chosen root for some terminal, since otherwise one could concatenate routes through that root. A pair of terminal-spanning trees, one in each direction, therefore yields a support meeting every such double loss. Single critical chains for any trip are tested separately with all destinations. The two files of loss labels agree for every ordered request.

### Fixed questions

Write $w(e)$ for the minimum interval count covering all positions of chain $e$. For a set, sum these weights. An interval cannot cover two chains. For each chain with a nonempty label every position is necessary. Compare a world in which it fails with the same world in which it stays open. For a double loss, first close a position of the other chain. The threatened request changes answer. Omitting the toggled position would make all reports identical. Full coverage also suffices by the union rule. With origin observations a position can be skipped exactly when all affected origins see it. In both cases greedy coverage from the first uncovered required position is optimal. One may start an interval there and extend it as far as allowed without losing any subsequent coverage.

With one possible failure even fully adaptive queries must pay the fixed central cost on the all-open transcript.

### Batches under two possible failures

Let $F$ be the chains with nonempty $A$. Join $e$ to $f$ in $Q$ when $B_{ef}$ is nonempty. For each chain define

$$R_e=\{f\ne e:\ B_{ef}\ne\varnothing\ \text{or}\ A_f\setminus A_e\ne\varnothing\}.$$

These are the additional chains whose loss changes the answer once $e$ is disabled.

On the all-open transcript let $P_h$ contain each relevant chain wholly covered by the end of batch $h$, and set $P_0=\varnothing$. With $r$ batches, $P_r$ contains $F$ and meets every edge of $Q$. Otherwise a missed failure or pair of failures can mimic the all-open answers. Every newly completed chain $e$ in the last batch must also satisfy $R_e\subseteq P_r$.

For any nested prefixes satisfying these conditions the minimum price with these completions is

$$\max\left(w(P_r),\ \max_{h,\ e\in P_h\setminus P_{h-1}}w(P_h\cup R_e)\right).$$

For necessity, place the first failure at a newly covered position on $e$ in its completing batch $h$. Earlier answers agree with the clear run. Every report of that batch is paid. On this one-failure trajectory one must eventually test every position of $R_e$, since a second failure at an untested one changes the answer. For $h=r$ this also proves the last-batch condition. Charging the union allows all overlapping and prepaid reports.

For sufficiency schedule whole chains at their completion batches, each with a minimum list. Two distinct disabled chains determine the result immediately. After just one, test every missing chain in $R_e$ in the next batch, if needed. Multiple negatives on one chain still certify only one disabled chain. With no negative answer return the all-open classification. This proves the formula. With unlimited adaptation, order chains by their individual completion times and use the same argument, allowing a final follow-up after any hit.

### Checking the minima

Delete $F$ from $Q$ and remove isolated vertices to obtain $H$. It has 202 vertices, 149 edges and 71 connected components, each with at most eight vertices. Every unforced hit requires all of $F$, since it has an empty single label. Thus we can subtract $w(F)$ and derive a lower bound on the reduced problem. We always check upper witnesses on the full instance.

The all-open completions on $H$ must cover its edges. If their weight equals the minimum vertex cover weight, then every checked vertex has an untouched neighbor by inclusion minimality. A first failure on the last checked vertex then costs at least one additional report. Otherwise the cover itself already costs at least one extra.
The exact cover weights for the five rows above are 254, 134, 100, 90 and 85, obtained by taking complements of maximum weight independent sets in each component. Adding $w(F)$ and one gives 475, 237, 175, 160 and 155. The full schedules attain all five.

To exclude lower two- and three-batch prices, the [checker](../access_audit/rounds.py) enumerates labels on each component, including omission. For each labeling retain the prefix costs and the maximum extra weight outside each prefix among neighbors of a vertex newly completed there. Check the last-batch rule and the cover. Combine components by adding prefix costs and taking maxima of extra weights. At a fixed extra cap one can discard any state dominated in every cost. Only states compatible with the trial budget can extend to a solution, since no weight is negative. Testing one below the witness suffices. All three-batch lower bounds except the individual-segment one already follow from the unrestricted result.

## Reproducibility and scope

The [summary](../results/access/summary.json) pins the inputs, sources and outputs. The [trip table](../results/access/trips.csv), [fixed lists](../results/access/reports.csv), [loss patterns](../results/access/losses.txt) and [adaptive schedules](../results/access/questions.json) allow separate inspection. See the [data guide](../../DATA.md) for replay and attribution. The [small graph tests](../../tests/test_access_cuts.py) and [batch tests](../../tests/test_access_batches.py) compare with direct enumeration. The additional synthetic games in the archive are test fixtures. No inference about the probability of a real-world event follows from the counts.

OpenAI Codex (GPT-6) designed this study, derived the arguments and implemented the checks. Separate AI passes examined the proofs and data. Independent human review and priority are unconfirmed.
