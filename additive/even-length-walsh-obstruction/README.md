# A Walsh congruence for uniform pair sums in groups of exponent four

The paper determines the full set of positive even lengths on C₄⁵. A length occurs precisely when it is r⁴, with either 16 dividing r or r=8m with m congruent to +1 or −1 modulo 16. In general exponent-four groups the paper proves the matching necessity of an earlier constructive congruence in a range depending on the rank and valuation.

[Manuscript](paper.pdf) · [Earlier positive construction](https://doi.org/10.5281/zenodo.24778758)

The Walsh congruence step uses the binary weight-distribution results of Brouwer (1993) and Simonis (1994). The present argument combines that result with an integer energy estimate on the cosets of the doubling subgroup.

The standard-library Python checker enumerates first- and second-moment states for rank five using the original coset energy bound. It also checks the Boolean-polynomial argument exhaustively for signed tables through rank four and on 258 tables in each of ranks five through eight. To reproduce the complete output run

```sh
python3 -I -B check.py | cmp - results.json
```

An independently implemented checker enumerates the rank-five integer histograms by multiplicity and verifies the bit-support bound on all 32,904 signed tables in ranks two through four. Its 32,768 first-discrepant-bit checks all pass.

```sh
python3 -I -B independent.py | cmp - independent.json
```

Run pdflatex twice on paper.tex to rebuild the PDF. The preprint consists of written proofs and bounded computational checks. It awaits external review.
