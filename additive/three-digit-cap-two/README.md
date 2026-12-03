# Singleton sums for sets of integers with at most three binary ones

The manuscript treats arbitrary infinite subsets of integers contained, apart from finitely many exceptions, in a finite union of translates of a common positive integer multiple of the binary weight-at-most-three support. If every sufficiently large integer has at most two unordered representations as a sum of elements of the set, infinitely many integers have exactly one. Equal summands are counted. The unrestricted Sárközy question remains open.

[Manuscript](paper.pdf) · [The earlier weight-two theorem](https://doi.org/10.5281/zenodo.24780874)

Reproduce the exact standard-library checks from this directory.

```sh
python3 -I -B exterior_check.py | cmp - exterior_check.json
python3 -I -B offset_check.py | cmp - offset_check.json
python3 -I -B low_residue_check.py | cmp - low_residue_check.json
```

- The exterior-algebra checker compares 33,200 five-bit and 14,400 six-bit target counts with actual integer sums. It tests 41,500 factored five-form coefficients and all 32,768 alternating two-forms on symplectic six-space.
- The independent offset checker tests 840 five-bit and 280 six-bit polynomial identities on 40 actual integer sets. It also checks a construction where six-bit parity alone permits four disjoint occupied triples and tests finite symplectic rank calculations.
- The low-residue checker tests 109,494 shifted quotients, including 15,840 low carries, together with 2,400 transfer identities and 491,520 graph matching tests. These support a separate verification of the two-high-bit endgame.

Run pdflatex twice on paper.tex to rebuild the PDF. The mathematical result rests on a written proof with finite computational evidence. External mathematical review is pending.
