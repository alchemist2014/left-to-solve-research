# Local difference patterns and square gaps in cyclic Sidon sets

Sárközy and Sós asked how the positive differences of a Sidon set fall into consecutive blocks and how large the gaps between them can be. This preprint gives the limiting frequency of each binary pattern for three classical families, and a separate lower bound for squared gaps that applies to every nearly full cyclic Sidon set. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question, Section 6, Problem 6.1](https://doi.org/10.1007/978-3-642-60408-9_11)

Take a cyclic set of marks, cut the circle, and record which positive integer distances occur between two marks. In each of the Singer, Bose-Chowla and Ruzsa families, roughly half the positions record a distance. Two consecutive positions both record a distance about one third of the time. In a window of any fixed length m, the number of occupied positions is asymptotically uniform on 0 through m. The detailed formula assigns a word with r occupied positions limiting frequency 1/((m+1) binom(m,r)). The proof includes a uniform relative estimate for growing m and every affine cut. Two thirds of consecutive gaps have length one in the limit. Every cut also has a gap of size at least a constant times √q.

A second result allows any cyclic Sidon set with k marks in v positions where v/k² tends to one at any rate. For a fraction tending to one of the cuts, the mean squared gap in its positive differences is at least (2−o(1)) log k. For the ordinary pair sums the corresponding bound is (8−o(1)) log k. Yu previously proved a stronger exponential tail for the latter statistic under v ≤ k². The paper extends the leading coefficient to moduli above k² with arbitrarily slow relative convergence. The unrestricted Erdős problem 153 remains open. [Yu's preprint](https://doi.org/10.5281/zenodo.24701351) · [Erdős problem 153](https://www.erdosproblems.com/153)

## Reproduce the finite checks

Use Python 3 and compare the full outputs in this directory.

```sh
python3 -B check.py | cmp - results.json
python3 -B independent.py | cmp - independent.json
python3 -B near_capacity.py | cmp - near_capacity.json
python3 -B finite_fibers.py | cmp - finite_fibers.json
python3 -B endpoint_audit.py | cmp - endpoint_audit.json
```

The first program constructs seven Singer examples over prime and nonprime fields. It verifies 17,900 shifted factorizations, 1,470 affine lifts, 293 sliding variances and 43,074 endpoint counts. The second independently constructs all three families at each of six primes through 17 and tests 335,466 word starts. The third exhausts every translation class with at least three marks at moduli 6 through 23. It verifies 1,178,960 endpoint identities on 19,618 cuts, including sets whose modulus exceeds the square of their cardinality. The fourth program tests exceptional quadratic directions, rational-function fibers and the interval-variance bound for both additional constructions. The fifth independently tests the endpoint comparison on every cyclic Sidon set of at least two marks through modulus 16. The asymptotic deductions are in the written proof.

The author directed this research. OpenAI Codex developed the arguments and implementations and conducted separate proof audits. The preprint awaits independent human review. [Sources and attribution](literature.md) · [License](LICENSE)
