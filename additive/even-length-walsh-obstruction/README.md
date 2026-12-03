# A Walsh congruence for uniform pair sums in groups of exponent four

Version 2 retains the rank-five theorem and adds the full positive even-length spectrum on C₄⁶. Each length is r⁴. In rank five either 16 divides r or r=8m with m congruent to +1 or −1 modulo 16. In rank six either 32 divides r or r=16m with m congruent to +1 or −1 modulo 16. The new necessity proof bounds the negative part of an integral self-convolution. The positive construction was established in an earlier preprint.

[Manuscript](paper.pdf) · [Version 1](https://doi.org/10.5281/zenodo.24779443) · [Earlier positive construction](https://doi.org/10.5281/zenodo.24778758)

The Walsh congruence step uses the binary weight-distribution results of Brouwer (1993) and Simonis (1994). The present argument combines that result with an integer energy estimate on the cosets of the doubling subgroup.

The standard-library Python checker enumerates first- and second-moment states for rank five using the original coset energy bound. It also checks the Boolean-polynomial argument exhaustively for signed tables through rank four and on 258 tables in each of ranks five through eight. To reproduce the complete output run

```sh
python3 -I -B check.py | cmp - results.json
```

An independently implemented checker enumerates the rank-five integer histograms by multiplicity and verifies the bit-support bound on all 32,904 signed tables in ranks two through four. Its 32,768 first-discrepant-bit checks all pass.

```sh
python3 -I -B independent.py | cmp - independent.json
```

The rank-six histogram checker enumerates multiplicities of possible lower Walsh values. It applies both moments and the two convolution restrictions from the proof. A separate positive checker builds multiplicity vectors by projecting roots of unity in concrete polynomial rings over Z/4. It computes the ordinary convolution after subtracting its constant background and counts all unordered pairs of distinct positions at every one of the 4,096 sums. It tests r=16, 240, 272, 32 and 96, including both boundary congruence classes.

```sh
python3 -I -B rank_six_histograms.py | cmp - rank_six_histograms.json
python3 -I -B rank_six_pairs.py | cmp - rank_six_pairs.json
```

Run pdflatex twice on paper.tex to rebuild the PDF. The preprint consists of written proofs and bounded computational checks. It awaits external review.
