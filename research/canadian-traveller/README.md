# The Canadian Traveller Problem

**Preprint collection, version 1 · 20 December 2026 · alchemist2014**

A traveller knows the road map but learns which roads are closed only at their endpoints. How much farther must the traveller go than someone who knew all the closures before leaving?

Start with [the nine-page proof](paper/build/short.pdf) and [its Lean theorem](formal/Short.lean). For the strongest general result in this collection, read [Selective returns](paper/build/selective.pdf). For the application, open the [Puerto Rico study](Puerto%20Rico%20road%20study.html) from disk in English or Spanish. [Download the complete collection](https://github.com/alchemist2014/left-to-solve-research/releases/download/canadian-traveller-v1/canadian-traveller-v1-complete.zip).

## Main results

In the general theorems, the map is a finite undirected multigraph with positive rational lengths. An adversary fixes a set $F$ of closures before the traveller draws any private random bits. Write $D$ for the shortest surviving distance and assume a route survives. The ratios below bound expected total distance divided by $D$, separately for every such fixed set.

* **Can a polynomial-time strategy beat the leading coefficient two?** [Bergé and Salaün, p. 239](https://lig-membres.imag.fr/bergep/tcs_2023.pdf#page=19) ask for this on general graphs. With a declared budget $k\geq\max(2,|F|)$, the [written proof](paper/build/selective.pdf) gives $1.632943k+1.154825$. A different rule needs no budget and gives $1.634395|F|+1.147993$. The arguments include polynomial bounds for time and private bits.
* **What does the proof assistant check?** [Short.competitive](formal/Short.lean) proves a simpler bound of $(65/33)|F|+2145/2048$ for positive integer lengths, together with arrival and an effort bound. The tree of decisions is fixed before the closures. [The written argument](paper/build/short.pdf) covers scaling to rationals and computing decisions in polynomial time. The stronger decimal coefficients above have written proofs, rational certificates and computational tests. They are outside that Lean theorem.
* **Could the declared-budget answer always be $k+1$?** The [earlier paper, §5](https://lig-membres.imag.fr/bergep/article_iscis.pdf#page=8) distinguishes the declared budget from the realized count. [Two closures already rule out three](paper/build/obstruction.pdf). A [chain with a fork](paper/build/comb.pdf) forces more than 3.00618644 against arbitrary randomized exploration. The accompanying 3.006187 upper bound is specific to that family.
* **How big is the gap?** If deleting the source leaves a tree, set $K=k+1$. For arbitrary route lengths the [worst-case optimum](paper/build/trees.pdf) is $K+\Theta(K^{1/3})$. This lower bound carries over to general graphs. The optimal general leading coefficient remains open.

See the [literature check](LITERATURE.md) for the earlier results, search scope and limits. A competitive ratio compares worst cases. It cannot forecast an individual trip.

## A common list of road reports

The historical experiment uses Puerto Rico road geometry, modelled direction permissions and 61 distinct site vertices. The study asks different questions about the same 3,660 ordered pairs.

| Task | Assumptions | Exact minimum in this model |
| --- | --- | ---: |
| [Guarantee travel](paper/build/shared.pdf) within twice the informed distance for each feasible trip | At most one closure, common fixed list, one segment per report | 533 |
| Same travel guarantee | Intervals along a single chain up to 250 m | 188 |
| [Recognize infeasible trips](experiments/access/README.md) before departure | At most one closure, fixed 250 m list | 74 |
| Same classification with up to two closures | Fixed 250 m list | 360 |
| Same classification with up to two closures | Two batches with answers between them | 182 |
| Same classification with up to two closures | Three batches, also optimal with unlimited adaptation | 175 |

An interval report asks if every segment it covers is open. A single segment is always allowed, even if longer than 250 m. The classification task assumes no free incident observations. The travel task gives them at each visit. Neither task assumes a probability distribution for the closures. They have different goals and the costs cannot simply be added.

**Offline study only.** Reports are assumed truthful and immediate. The road snapshot postdates Hurricane Maria. The experiments cannot establish actual access in the storm, conditions today or whether a route is safe. See the [data, source and license notice](DATA.md), the [viewer guide](atlas/README.md) and the [multiple-closure protocol](experiments/PROTOCOL.md).

## Guide to the 24 papers

The collection includes intermediate improvements so each method can be examined on its own. The strongest result in one model need not apply to another.

| Area | Papers |
| --- | --- |
| General undirected algorithms | [Short proof](paper/build/short.pdf), [initial bound](paper/build/traveller.pdf), [ordered searches](paper/build/ordered.pdf), [two endpoint prices](paper/build/oriented.pdf), [selective returns](paper/build/selective.pdf) |
| Exact small cases and lower bounds | [One blockage](paper/build/one-blockage.pdf), [two and three](paper/build/obstruction.pdf), [chain and fork](paper/build/comb.pdf), [logarithmic gap](paper/build/logarithmic.pdf) |
| Structure of the map | [Unequal tree routes](paper/build/trees.pdf), [route count](paper/build/size.pdf), [layered search](paper/build/layers.pdf), [cyclic search](paper/build/cyclic.pdf), [splitting a network](paper/build/cells.pdf) |
| Series and parallel routes | [Price of information](paper/build/parallel.pdf), [series-parallel search](paper/build/series.pdf), [using the history](paper/build/history.pdf) |
| Directed routes and checking ahead | [One-way moves](paper/build/continuation.pdf), [advance reports](paper/build/one-way.pdf), [limiting detours](paper/build/deadlines.pdf) |
| Choosing reports together | [Shared lists](paper/build/shared.pdf), [staged choices](paper/build/staged.pdf), [pairs of reports](paper/build/upgrades.pdf), [allocating checks](paper/build/allocations.pdf) |

## Verification

* [Run the algorithms](ctp/README.md) and [repeat the checks](VERIFY.md). The papers state the ranges of their finite checks. A finite enumeration tests the listed cases. The general statements depend on their proofs.
* [Lean scope](formal/README.md). Ten files and their verification records distinguish full graph reasoning from conditional arithmetic, finite lower bounds and other components. No claim is made that Lean verifies the Python, C++ or the road data.
* [Road certificate replay](experiments/shared_audit/README.md) and [staged study](experiments/staged/README.md). The archived measurements can be inspected independently of the optimizer.

## Credit and review status

The project director commissioned the investigation and publication. OpenAI Codex (GPT-6) identified the research targets, developed the arguments, wrote the code, prepared the data and manuscripts, and ran the checks. Separate AI passes attempted to refute the claims. **Independent human review and priority are unconfirmed.** The series is offered for scrutiny as research preprints.

Roads and coastline © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/). The [source notice](DATA.md) identifies the separate FEMA, DHS and typeface terms.
