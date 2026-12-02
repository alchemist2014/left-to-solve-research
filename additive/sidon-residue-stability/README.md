# Fourier uniformity and biased residue classes for almost distinct pair sums

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [License](LICENSE)

Consider an $n$-element subset of the integers from 1 to $N$, where $N/n^2$ tends to one. Its pair-sum deficit $D$ counts the number of unordered pairs, allowing equal elements, beyond one representative per distinct sum. If $D=o(n^{6/5})$, a persistent bias at any Fourier frequency forces a positive fraction of the marks to share a reflection center. The manuscript gives finite estimates for Fourier coefficients, joint position and residue frequencies, and the difference between the occupied-sum residue law and the convolution of the mark law.

A family attaining the minimum deficit for a symmetric $2k$-element set exhibits persistent parity bias. The deficit is exactly $k-1$. The limiting proportion of odd occupied sums is $2/\sqrt{3}-2/3$, about 0.4880. A fixed-modulus generalization realizes any symmetric probability vector satisfying the coordinate cap in Theorem 3. The examples establish the order of deficit at which universal equidistribution can fail. The exact threshold constant remains open. A second construction leaves the middle third of the ambient interval empty at a limiting deficit of one third of the mark count. It biases the parity of occupied sums at deficit ratios arbitrarily close to one third from above.

## Earlier work

Lindström proved equidistribution of extremal Sidon sets in residue classes. Ortega and Prendiville obtained Fourier uniformity, answering a question of Erdős, Sárközy and Sós. The positive theorem adapts their differencing argument and uses a reflection estimate from a companion manuscript. The construction uses Singer sets and the folding method of Erdős and Freud. The sublinear deficit case also follows by deleting at most $D$ marks and applying exact Sidon equidistribution. [Lindström](https://doi.org/10.1006/jnth.1997.2217) · [Ortega and Prendiville](https://doi.org/10.5802/jtnb.1239) · [Erdős and Freud](https://doi.org/10.1016/0022-314X(91)90083-N) · [Companion manuscript](https://doi.org/10.5281/zenodo.24751139)

## Reproducibility

The three programs use the Python standard library. Run the following commands from this directory.

```sh
python3 -I -B check.py > run.json
diff -u results.json run.json
python3 -I -B independent_check.py > independent-run.json
diff -u independent_results.json independent-run.json
python3 -I -B endpoint_windows.py > endpoint-run.json
diff -u endpoint_windows.json endpoint-run.json
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The [main program](check.py) enumerates every subset of size at least two of the intervals of lengths 3 through 10. Across 1,980 inputs it makes 71,968 Fourier evaluations, 17,992 kernel checks, 215,904 localized cell-scale checks and 23,760 residue and joint partition checks. It also checks eight parity examples at primes through 251 and twenty general residue-profile examples. [Exact results](results.json)

The [second program](independent_check.py) checks a deletion witness for all 8,191 nonempty subsets of a 13-element interval. It independently finds a cyclic difference-set parent of order 31 and tests 1,767 translated and thinned subparents under 7,068 residue projections. These finite enumerations complement the mathematical proofs. [Independent results](independent_results.json)

The [endpoint-window checker](endpoint_windows.py) verified all 10,354 choices of the two subsets across all endpoint widths and translates of the order-three Singer design. It also directly counted every unordered sum in 16 endpoint-window examples through prime 251. [Exact counts](endpoint_windows.json)

## Attribution

The author directed the research and publication. OpenAI Codex developed the arguments, wrote the manuscript and implemented the checks. A separate Codex review examined the mathematical derivations and independently implemented the second checker. The manuscript has not undergone external peer review.
