# Infinitely occupied residue classes and uniquely represented sums

For an infinite set of nonnegative integers, count unordered pairs, including equal marks. If every sum has at most two representations and only finitely many have exactly one, the primitively normalized set must occupy at least three classes infinitely often modulo every integer q≥4. More generally, two infinite colors are possible only when their difference has order two or three. In the latter case an additional finite color is required. Existence remains open in Sárközy's original question.

For any bounded pair multiplicity the number of infinitely occupied classes grows without bound along every unbounded divisibility chain under the same finite-singleton hypothesis. The result specifies no rate. [Manuscript](paper.pdf) · [Sárközy’s source question](https://doi.org/10.1007/978-3-540-32439-3_15) · [Chen and Lv’s density theorem](https://doi.org/10.5486/PMD.2018.8175)

## Reproduction

The Python checker uses the standard library. Run it from this directory.

```sh
python3 -I -B check.py | cmp - results.json
```

It tests the odd part of the modulo-four identity on all pairs of subsets of {0,1,2,3,4}, carry terms in the residue matrix, and two-color geometry at moduli up to 40. A direct integer counter verifies the negative control through 262,144. Compile paper.tex twice with pdflatex to regenerate the four-page paper. The results have written proofs, bounded computational checks and a separate AI-assisted mathematical review. They await external review.
