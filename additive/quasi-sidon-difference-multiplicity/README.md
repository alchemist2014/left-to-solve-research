# Three occurrences of a difference in a quasi-Sidon set

**Correction in version 2, December 2, 2026.** On November 30, @MBimrose proposed controlling the multiplicity beyond two, recorded the density implication from window counts, and reported finite evidence for the first small-deficit threshold. Version 1 omitted these earlier contributions. The manuscript now credits both desk notes and distinguishes their proposed linear inequality from the nonlinear bound proved here. A 512-element example disproves that linear inequality. It does not settle the desk's density-scale asymptotic question. [Triple-difference note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520) · [Window implication, note 731453](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=731452) · [Archived first version](https://doi.org/10.5281/zenodo.24760159)

For a finite integer set A of n marks, let D count how many unordered sums are lost to repetition, namely n(n+1)/2 − |A+A|. Let S₂ count occurrences of positive differences beyond the first two at each distance. The paper proves S₂ ≤ 2^(−1/4) D^(3/2) + 2D. It determines the exact minimum D for the first two positive values of S₂. Three units of deficit are needed for S₂ ≥ 1 and five for S₂ ≥ 2. [Paper](paper.pdf) · [TeX source](paper.tex)

If D = o(n^(4/3)), the largest successive gaps among the positive differences and among the sums both tend to infinity. The same conclusion holds with D = o(n²) if any fixed number of reflections sends all but o(n) marks back into the set. The full bounded-gap question at D = o(n²) and the optimal exponent in the multiplicity estimate remain open in this work.

The gap deductions use an earlier finite endpoint inequality. Erdős and Freud's construction is a classical example with one repeated center. Ruzsa proved that almost-distinct sums can coexist with a subquadratic difference set, which rules out extending the multiplicity estimate by directly bounding all excess above a fixed multiplicity throughout the quasi-Sidon range. [Endpoint inequality](https://doi.org/10.5281/zenodo.24759766) · [Erdős and Freud](https://doi.org/10.1016/0022-314X(91)90083-N) · [Ruzsa](https://doi.org/10.1007/BF00050906) · [Erdős, Sárközy and Sós](https://doi.org/10.1006/jnth.1994.1040)

For the same restricted deficit, at most (√2 + o(1))√M marks fit in [1,M]. For an increasing infinite sequence whose first n marks satisfy Dₙ = o(n^(4/3)), the ratios aₙ/n² are unbounded. This gives a partial answer to Cilleruelo's prefix question. If Dₙ = O(n^α) for a fixed 0 ≤ α < 4/3, the paper gives an explicit positive lower bound on the limsup of aₙ/(n² log n). The unrestricted finite density question, Erdős problem 840, allows Dₙ = o(n²). [Cilleruelo's manuscript](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf) · [Pikhurko's unrestricted finite bound](https://doi.org/10.1016/j.disc.2006.05.003)

## Reproduction

Use Python 3 with its standard library. Run the scripts from this directory. Compile the manuscript twice with `pdflatex paper.tex`.

* `python3 -B check.py | cmp - results.json` tests 8,178 integer sets through diameter 13 at 24,148 thresholds. It checks 86,397 triples with an unpopular cross sum, 52,170 all-popular triples, 51,829 reflection covers and the two extremal examples in Lemma 2. [Implementation](check.py) · [Results](results.json)

* `python3 -B independent.py | cmp - independent.json` checks every fractional triple charge for 8,192 translated sets through diameter 13 at 24,162 thresholds, including 229,888 triples and 49,152 midpoint collisions. [Independent verifier](independent.py) · [Results](independent.json)

* `python3 -B prefix.py | cmp - prefix.json` checks the finite overlap, energy and Cauchy inequalities for all 4,095 nonempty subsets of [1,12] at 45,057 scales, plus 548,862 cumulative mass bounds. [Prefix checker](prefix.py) · [Results](prefix.json)

* `python3 -B counterexample.py | cmp - counterexample.json` reproduces the sum and difference histograms for the explicit counterexample. [Computation](counterexample.py) · [Exact counts](counterexample.json)

The author directed the research. OpenAI Codex (GPT-6) developed the proofs, text and code and ran separate verification passes. External peer review is pending. [License](LICENSE)
