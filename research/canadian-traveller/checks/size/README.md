# How route count affects a tree search

The [research draft](../../paper/build/size.pdf) assumes the map becomes a tree after deleting the source. Each surviving choice of a first edge gives one route. The problem permits many overlapping routes and several closures on one route. A separate promise restricts closures to at most one on each route. The estimates describe worst cases and have large constants. Use the implementation for offline research.

## Reproduce the results

Run from the directory containing `ctp`. The seven programs need Python 3.11 or newer and the standard library. Keep assertions enabled. The commands below use Bash and preserve the stored results.

```sh
set -e
python3 -B -m unittest discover -s tests -p 'test_size*.py'
out=$(mktemp -d)
for part in lower positive parameters posterior orders pilot walk
do
    python3 -B -m "checks.size.verify_$part" > "$out/$part.json"
    cmp "$out/$part.json" "checks/results/size/$part.json"
done
```

To inspect the large example quickly, use only the two polynomials in Section 14.4. This does not construct any physical map.

```python
from fractions import Fraction as F
from checks.size.verify_positive import perfect

N, K = 4096, 32768
row = perfect(N, K, F(14, N), replay=False)
print(row["first_side"], F(row["excess"]))
```

The output is `587 112376869949572515003865983557/160489178656692263377753341952`. With 586 or fewer untouched combs, the first choice in the next comb is a final arm. At 587 the preferred choice changes to a side. The fraction is the exact excess over K in the ratio of the optimal expected physical cost to the expected informed cost for the specified hidden distribution. The weighted average yields a fixed-world lower bound. It leaves open the minimax value of the entire map.

## Compare information models

The [relaxed search](../results/size/lower.json) grants a failed component's identity and ignores the cost of its tree edges. The [full-probe solver](../results/size/positive.json) prices every edge, including the cheapest way back after failure. The [unrestricted physical solver](../lower/verify_physical.py) can also turn around early. It conditions on all incident observations and uses certainly open edges to price the next arrival at an informative vertex or the target. The exact reduction to full probes uses Lemma 16, including the bound on the tree part of each route.

The lists below give the populations behind the numbers.

* The relaxed one-level panel uses seven pairs (N,K) in {(2,4), (2,5), (2,6), (3,5), (3,6), (4,6), (4,7)} and three pairs (price increment, discount) in {(1/32,1), (1,1), (1/2,1/2)}. All 21 relaxed minima agree with the unrestricted minimum at zero tree length. The physical solver evaluates 12,900 posterior sets summed across settings for each tree-length convention, including subproblems potentially unreachable from the source.
* The positive panel also uses (2,8), (3,8), (4,8). The full-probe and unrestricted values agree in all 30 settings. On 12 perfect trees the two-polynomial solution agrees as well. At the two much larger sizes the programs compare the sums with the linear recurrences. Neither program builds those graphs.
* The separate table fixes N = 2 and tests seven small configurations up to three levels or three sides. All use both slot recursions. The first five also use the unrestricted solver. The first row overlaps the above panel. There are 34 distinct positive-length unrestricted comparisons in all. The last two rows use the full-probe lemma only for the physical optimum.

Costs and masses each use the common denominator `scale`. All weighted totals omit the common probability of one hidden draw and are in units of `1/scale**2`. The small configurations probe the calculation well below the range in which the asymptotic construction is guaranteed to give a positive excess.

## Verify parts of the proof

| Result file | What it checks |
| --- | --- |
| [Parameters](../results/size/parameters.json) | Integer roots, floors and ceilings at 7,752 capped and 867 uncapped settings. The budget formula is compared by thirtieth powers at 1,960 finite and 140 infinite cap settings. The final coefficients are compared as fractions. |
| [Adaptive observations](../results/size/posterior.json) | All 2,832 state vectors for (N,h) in {(3,4), (4,3), (5,2)}, including 177 of zero probability, with 17,376 alternative equalities. Exhaustive draws for three selected policies give 25,752 draw and policy pairs, 34,051 grouped prefixes and 1,999 multi-level jumps. All 44,698 charges use distinct trials within their run. An additional 14-comb boundary case charges 90 of 91 alternatives because a late prefix is too unlikely. |
| [Order conditioning](../results/size/orders.json) | All 512 orders on a ten-leaf example, with 97,010 endpoint groups and 1,408 balances. The 316 exact moment bounds use 522,240 order and subset combinations. The threshold 1/2 stresses the calculation alongside the theorem's 1/100. |
| [Pilot choices](../results/size/pilot.json) | The 2,264,320 synthetic local states include 27,840 distinct cached veto checks against direct enumeration. All 39,392 state changes touch a listed threshold. The 22,229 unchanged choices on crossing the ordinary cutoff include 3,796 whose marker and trial positions differ. Small squared thresholds deliberately exercise both veto outcomes. |

## Verify physical decisions

The [policy](../../ctp/size.py) receives a public map and an attempted-edge callback. The [independent reconstruction](verify_walk.py) starts from precomputed fixture paths, a hidden closure set and specified random choices. It sorts routes by path signs, checks every marker against its own prefix minimum and expands each trip into actions. It compares the attempted edges, outcomes, consumption and widths of random draws, failure records and costs, then calls `ctp.sim.audit` for continuity and arrival.

The [walk results](../results/size/walk.json) give 43,416 comparisons in the main panel. There are four reduced unordered binary shapes on two through four leaves, 1,412 combinations of price assignments and feasible closure sets per palette, and 10,872 combinations with reversal masks. The budget is the larger of one and the closure count. A mask is repeated across visited buckets. Each row is a set of policy evaluations and can include identical physical walks.

| Policy | Walks | Fixed choices |
| --- | ---: | --- |
| Wide | 10,872 | Prices in {1, 7/4}, shift zero, minimum labels, pilot off |
| Wide, pilot active | 10,872 | Same, with W = 1 and pilot grid fraction 31/32 |
| Wide under the promise | 5,400 | Same prices and shift, all applicable closure masks |
| Narrow | 10,872 | Prices in {1, 11/10}, last mixture and shift tickets when used |
| Narrow under the promise | 5,400 | Same prices and shift ticket, all applicable masks |

Two additional panels bring the total to 43,760. The smaller trees exercise no change of arm by the pilot. A three-route tree with an eleven-edge common path and public k = 15 gives 88 walks with 71 changed pilot choices. Eight leaves at and just below a variance threshold give 256 walks. These tests use selected random tapes. They do not enumerate the full distribution of the algorithms.

## Check cyclic search

The [second draft](../../paper/build/cyclic.pdf) gives a rule without a closure count under the one-closure-per-route promise. Its checks also use Python and the standard library, with assertions enabled.

```sh
set -e
python3 -B -m unittest discover -s tests -p 'test_cyclic*.py'
out=$(mktemp -d)
for part in cyclic cyclic_value cyclic_nested
do
    python3 -B -m "checks.size.verify_$part" > "$out/$part.json"
    cmp "$out/$part.json" "checks/results/size/$part.json"
done
```

* [Physical traces](../results/size/cyclic.json) cover 8,922 selected runs. The independent reconstruction enumerates simple paths and uses the first failure of each to recover exclusion groups. It checks 160,449 attempted steps, 102,437 trial and sampling records and 14,743 random words. These include 746 acceptances on already excluded leaves.
* [Exact probabilities](../results/size/cyclic_value.json) cover 4,116 bucket cases, 20,755 states, 4,368 price comparisons and a thirteen-route example averaged over all 262,144 shift choices. The acceptance sum is 347,511,158,376. The expected ratio in the example is exactly 3602198175033793/281474976710656.
* [Nested failures](../results/size/cyclic_nested.json) cover 28 small runs and an analytic counterexample to extending this particular rule without the promise. For 12,289 routes and 8,192 closures the expected ratio exceeds 8,981 while the proposed extension would give less than 8,764. The program counts shifts by exact thresholds. It does not simulate the large example.
