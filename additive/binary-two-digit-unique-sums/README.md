# Sums with one or three representations among binary integers of weight at most two

If A is any infinite subset of the nonnegative integers whose binary expansions have at most two ones, infinitely many integers have exactly one or exactly three unordered representations as a sum of two elements of A. A summand can be used twice. If every sufficiently large target has multiplicity at most two, infinitely many targets are uniquely represented.

The paper also gives a set on this support with maximum multiplicity four whose only unique sums are 0 and 3. The full positive support has maximum six and unique sums 2 and 3. Sándor's cap-three construction concerns the unrestricted integers. Version two proves that an eventual cap of three still forces infinitely many unique sums. The cap-four example is sharp. The conclusion persists if all but finitely many elements lie in an affine image of the digit support. A finite nonempty set of exceptions itself forces infinitely many unique sums, independently of a cap.

[Manuscript](paper.pdf) · [Sárközy’s original question, Section 4, Problem 1](https://doi.org/10.1007/978-3-540-32439-3_15)

The standard-library checkers can be replayed from this directory.

```sh
python3 -I -B check.py | cmp - results.json
python3 -I -B full_support.py | cmp - full_support.json
python3 -I -B independent.py | cmp - independent.json
python3 -I -B threshold.py | cmp - threshold.json
python3 -I -B outliers.py | cmp - outliers.json
python3 -I -B palette_review.py | cmp - palette_review.json
```

The first enumerates all five-position digit supports and all six-vertex graphs. The second verifies the positive full-support example through 32,768. The third tests all four-type assignments on seven positions and every target of the cap-four construction through 65,535. The cap-three checker tests 83,968 carry targets, 32,768 labeled graphs and 1,056 affine outlier targets. The independent palette checker tests 8,208 transition masks and 87,380 cyclic words. The final separate outlier check tests 4,644 pairs. Run pdflatex twice on paper.tex to rebuild the manuscript. External mathematical review is pending.
