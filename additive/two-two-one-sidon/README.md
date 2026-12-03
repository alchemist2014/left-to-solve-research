# Subsets avoiding 2x+2y+z=w in three classical cyclic Sidon constructions

Version 2 extends the theorem to the ordinary equation Ax+2y+z=w for each fixed integer A≥2. Among the marks of an affine integer lift of the planar Singer, quadratic Bose-Chowla or Ruzsa parent, the largest avoiding subset has relative size (A+2)/(A+3)+o(1), uniformly over translations and unit dilations as the field order tends to infinity. The marks strictly above v/(A+3) attain the limit. The normalized symmetric difference from this upper interval is at most (2A+5) times the density deficit plus o(1). These conclusions hold whether all solutions or only pairwise-distinct solutions are forbidden. The title and the complete proof of A=2 are retained for version continuity. [Version 1](https://doi.org/10.5281/zenodo.24766866) · [Preceding one-weight row estimates](https://doi.org/10.5281/zenodo.24766452)

Hancock and Treglown already obtained the exact maximum n−floor(n/(A+3)) for the entire integer interval when repeated variables are allowed. Tung constructed other Sidon sets of order square root of the modulus that avoid this relation altogether. The present transfer and stability theorem concern the three specified sparse parent families and all their affine lifts. [Dense interval theorem](https://doi.org/10.4064/aa8522-6-2017) · [Tung, Theorem 1.12](https://arxiv.org/abs/2606.30767v2)

In odd toric characteristic outside pure Frobenius powers the proof bounds exceptional rows and branch intersections of a quartic cover. When A is an odd pure Frobenius power, a change of distinguished physical input allows use of the earlier one-weight estimates. Characteristic two instead uses the second slot's Frobenius permutation. These permutations are used only in the modular mixing proof. The ordinary upper interval is always in the original coordinates. Ruzsa uses quadratic and cubic covers. Field order grows with A fixed. The theorem gives no uniformity for growing A. These AI-assisted preprints have no external peer review or formal proof verification.

## Reproduction

Build with pdfLaTeX twice from this directory. The main TeX file inputs ruzsa.tex and general_weight.tex. All Python tools use the standard library.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 -B check.py | cmp - results.json
python3 -B critical_audit.py | cmp - critical_audit.json
python3 -B physical.py | cmp - physical.json
python3 -B ruzsa_links.py | cmp - ruzsa_links.json
python3 -B general_rows.py | cmp - general_rows.json
python3 -B general_branch.py | cmp - general_branch.json
python3 -B finite-maxima/verify.py | cmp - finite-maxima/verification.json
c++ -O2 -std=c++20 finite-maxima/maximum.cpp -o /tmp/two-two-one-maximum
/tmp/two-two-one-maximum < finite-maxima/parents.txt | cmp - finite-maxima/maxima.txt
```

- check.py uses line_model.py and toric_field.py to construct the toric parents. It compares direct modular coefficients with quadratic and quartic fibers in 74,082 cases. The fields of orders 3, 5, 7, 9 and 11 have complete affine coverage through equivalent translates. The fields of orders 13, 17 and 19 have five selected reduced translates each. The Hasse bounds on small quartic products are loose; the exact fiber and critical polynomial identities provide separate tests.
- critical_audit.py checks the quotient derivative independently and enumerates all 339,088 rational moving-branch incidences at primes 3, 5, 7, 11, 13, 19, 31, 37, 41 and 61.
- physical.py checks both ordinary conventions in 4,598 toric affine parameter pairs. The 730,024 subsets per convention include complete affine coverage at orders 2, 3, 4, 5 and 7 and selected parameters at 8 and 9. It also tests the characteristic-two bijection on 55,254 physical triples.
- ruzsa_links.py checks quadratic and cubic fibers over every shift (H,D) at primes 5, 7, 11, 13, 17 and 19. It includes 403,848 finite fiber identities, the two normalized curve point counts, and an independent physical check of 270,976 ordered triples.
- finite-maxima/ uses the fixed parent representatives from the companion paper. The C++ census obtains both finite optimum distributions at 44,900 affine parameter pairs across 32 choices of family and order through 23. The separate Python search exhausts all 81,368 subsets at 1,902 parameter pairs through order five. Individual affine parameters can generate the same subset. These counts describe actual parameter coverage.

For the new coefficient extension, general_rows.py checks 1,778,620 toric input triples, 225,362 modular completions, 892,378 permuted triples, 85,096 Ruzsa row cells, 77,874 Ruzsa completions and 594 binomial tests. The branch checker general_branch.py separately tests 230,930 moving-branch incidences for weights 2,3,4,5,6,7,8,9,10,12 at field orders 5,7,9,11,13,19,27. These finite tests check the parameter substitutions, exceptional fibers and modular-coordinate identities. The uniform geometric estimates and the continuum argument prove the asymptotic conclusion.

The original verification.json records version 1. The new verification_v2.json records the two version 2 replays and the version 2 PDF hash.

The principal directed the investigation. OpenAI Codex (GPT-6) developed the mathematics, code and text. Separate AI reviewers checked the row covers and continuum argument. The package is licensed under CC BY 4.0.
