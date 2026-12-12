# Three exterior marks cannot give a three-row failure

**Claim.** Under the hypotheses of [When one deletion fails for generalized Sidon sets, Theorem 1](https://doi.org/10.5281/zenodo.25132459), suppose exactly three marks have no partner at the designated sum. If one deletion fails, then there are exactly two other excessive sums, b=4 and g=3. In particular the three-row alternative of that theorem cannot first occur at k=3.

The theorem already reduces a three-row failure to 5≤b≤7, and b+3=2g+1 forces b=6, g=4. Work in the centered coordinates of the paper. There are 13 marks including ten core marks F forming opposite pairs. The remaining three marks O have no opposite in A. Each noncentral excessive support consists of O and a six-point core row U. The three rows have empty common intersection. Two rows overlap in at most three core marks. The four-point complementary blocks cover F, with two surplus incidences in total. Thus either one mark is in all three complementary blocks or two points lie in two each.

## Rational calculation

There are 286 choices for the ranks of O. Remaining core ranks pair in reverse order. At each placement try all 210 choices for U. In the nine-point support E=O∪U, the median rank m is the diagonal and the partners pair by reversal. A nonzero sum shifts the partners of every mark in U strictly in the same direction from their central mates. This test leaves 26,284 rows across the placements.

Two compatible rows, in increasing median order, have strictly increasing partner ranks for each shared mark and satisfy the intersection bound. There are 188,758 compatible ordered pairs. Enumerate every triple of pairwise compatible rows at each placement and require an empty common core intersection. Of the resulting 19,196 cases, 834 use nine core points and 18,362 use ten.

Use 13 unknown increasing coordinates. For central mates impose zᵢ+zⱼ=0 and for each support pair impose zᵢ+zⱼ=2zₘ. These equations are necessary, and the arithmetic uses rational numbers throughout. The complete kernels describe every possible set regardless of span.

* 19,142 kernels are zero.
* All 54 remaining kernels are lines. Of these, 28 force equal marks and 16 give an exterior mark an opposite.
* For the remaining ten, the oriented generator has strictly increasing coordinates. Compute all positive difference multiplicities after translating and dividing by the gcd of the gaps. The maxima are nine in six cases, ten in two cases and eleven in two cases, all exceeding six. The [output](triple.json) lists a difference and its starts for each.

Every admissible set on a line would give the same order and multiplicities, so no three-row failure survives. This establishes the claim by finite calculation.

## Cross-check

A separate integer implementation omits both partner-order tests. Enumerate 28,000 triples of four-element core complements with pairwise intersections at most one and union F. Combine with all 286 choices of exterior ranks. Keeping distinct medians gives 3,892,000 systems. Substitute five signed coordinate pairs for the ten core marks and keep three exterior variables, so there are eight columns. Eliminate using integer cross-multiplication and gcd reduction with signed overflow trapping. Every kernel of dimension two through four forces an invalid coincidence. The same ten ordered candidates remain and give the same maxima. The rational implementation is sufficient for the claim.

From this folder, on Linux with Python 3.10 or newer, GNU C++17 and bubblewrap, run both comparisons. The first command prints a pass for each check. The second is silent on success.

```sh
sh replay.sh
sh alternate.sh | diff - alternate.txt
```

[Primary checker](triple.py) · [Second checker](alternate.cpp)

The rational kernel routine is reused from the [two-exterior proof](https://github.com/alchemist2014/left-to-solve-research/blob/fd1a462102e9c55f311b4426b14506aebbf13825/additive/one-deletion/ranks.py). OpenAI Codex supplied both implementations and this written extension under the research director's direction. The computation has no Lean certification or independent human review. The earlier literature screen does not establish priority.
