# Excluding three noncentral excessive sums with five exterior marks

## Reduction and ranks

Use the hypotheses of [When one deletion fails for generalized Sidon sets](https://doi.org/10.5281/zenodo.25132459), Theorem 1. Suppose five exterior marks admit a one-deletion failure with three noncentral excessive sums. The theorem gives 9 ≤ b ≤ 11. Since b+5 = 2g+1, necessarily b=10, g=7. Work in doubled coordinates centered at zero. The core F has 16 marks in opposite pairs. In order of increasing nonzero sums, each support contains all five exterior marks plus ten from F and has its diagonal at its median. Write U,V,W for the three six-element subsets omitted from F. Their union is F, and pairwise intersections have size at most one.

Reflect if necessary so that the later two sums are positive. Let x be the least mark, with R the largest core mark. We have x ≤ −R. If x belongs to a later support of sum t, its partner t−x exceeds R and is exterior. Thus the partner lies also in the first support of sum t' < t, forcing x+t'−t below x. Consequently x belongs to F, and V and W intersect exactly at x. The first omission U consists of the five core marks outside V∪W and one of the eleven marks in V∪W. The choice x is included. It accounts for a point omitted three times.

Try all five exterior ranks among ranks 1 through 20. The central support and every proposed noncentral support pair in reverse rank order. For any two rows whose sums increase, the partner ranks strictly increase at every shared rank. In particular the comparison with the central pairing determines the sign of each possible row. Noncentral medians must increase with their sums. Check these necessary conditions, retaining the specified intersections. All ranks start at zero.

## Propagating from two diagonal loops

Fix two proposed rows, the second positive and larger than the first. Include the central pairing. In the same-sign case write their medians as d and d+e, and in the mixed case as −d and e, with d,e positive in both cases. Start from the two median ranks. A known linear form z at a vertex gives the form 2m−z at its mate on a row with median m, with m=0 on the central row. Visiting a previously reached rank gives a necessary equation ad+be=0. Discard the zero equation. Every other equation must have ab<0 and force the same positive ratio (d,e) proportional to (|b|,|a|).

In increasing rank order check the reached coordinates. If a ratio is known they must increase strictly at that ratio. Otherwise reject when a successive difference has both coefficients nonpositive. No requirement is placed on unreached components. Apply this necessary test first to the later two rows for all compatible choices of the first row together, then to both remaining pairs. A candidate must survive all three tests.

There are at most 21 ranks. For every new form each coefficient grows in absolute value by at most two, starting at most one. Even including one final edge to an already reached point, the bound 43 suffices. Products of two coefficient differences are bounded by 86². No scalar test approaches the signed 32-bit limit. Counters use 64-bit integers and compilation uses signed overflow trapping.

## Full equations

For each survivor use 21 coordinate variables. Put z_i+z_j=0 for each central pair. Each other pair of distinct ranks i,j in a reflected support with median rank m gives z_i+z_j=2z_m. Solve the full homogeneous system exactly over the rationals. Equal coordinates or an exterior point equal to the negative of any coordinate throughout the kernel invalidate the candidate. For a remaining line orient its generator by the endpoint order. Check strict rank order, translate and divide by the gcd of all differences, then test positive difference multiplicities. The program stops if an unresolved space or potential witness survives.

## Outcome

The exhaustive support search has no cutoff on the span. The complete run took 47 seconds on this machine.

| Stage | Count |
|---|---:|
| Exterior placements | 15,504 |
| Rows with a consistent sign | 37,858,403 |
| Positive rows omitting rank zero | 18,615,731 |
| Ordered compatible later pairs | 278,665,673 |
| Later pairs permitting at least one first row in rank order | 45,840,178 |
| Such later pairs passing their two-loop test | 778,938 |
| Triples passing all three two-loop tests | 1,853 |
| Of these, triples with one point omitted three times | 71 |
| Full systems of nullity zero | 1,740 |
| Full systems of nullity one | 113 |
| Lines with a coincident pair | 2 |
| Other lines with an exterior mate | 91 |
| Remaining lines exceeding the difference cap | 20 |

The last twenty normalized generators have peak positive difference multiplicities 14, 15, 16 and 17 in respectively three, four, seven and six instances. The receipt gives the generator, marked sum, difference and all its starting points in each case. All exceed 10. Thus five exterior marks cannot give a failure with three noncentral excessive sums. Under the stated hypotheses any five-exterior failure has two such sums and b=6, g=5.

## Reproduction

On Linux with Python 3.10 or newer, GNU C++17 and bubblewrap, run the command below from this folder. Identical output gives no diff.

```sh
sh k5-triples-dec12.sh | diff - k5-triples-dec12.json
```

[Rank and two-loop enumeration](k5-triples-dec12.cpp) · [Rational solver](k5-triples-dec12.py) · [Sandbox launcher](k5-triples-dec12.sh) · [Receipt](k5-triples-dec12.json)

OpenAI Codex developed this extension under the research director's direction. It uses the [four-exterior rank strategy and rational solver](https://github.com/alchemist2014/left-to-solve-research/blob/4f41fba47e6dc28e84df974df4c736c140c41f92/additive/deletion-counts/four/triple.md) with a new two-loop elimination step. This is a written argument and exact computer-assisted exclusion. It has no independent human review or Lean certification. No priority claim is made.
