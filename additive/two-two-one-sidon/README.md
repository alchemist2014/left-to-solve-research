# Subsets avoiding 2x+2y+z=w in three classical cyclic Sidon constructions

The manuscript proves a uniform asymptotic retention fraction of 4/5 for ordinary representatives of all affine lifts of the planar Singer, quadratic Bose--Chowla and Ruzsa sets. Keeping the marks above v/5 attains the bound. For either convention on distinct coordinates, any subset within o(k) of the extremum differs from this upper interval in o(k) marks. The preceding result treated equations Lx+y+z=w. [Preceding paper](https://doi.org/10.5281/zenodo.24766452)

The proof uses two arbitrary marked coordinates including the first input. A quartic cover with geometric group S4 handles the two toric families in odd characteristic, including the wild residual branch in characteristic three. An explicit Frobenius bijection handles even field orders. The Ruzsa calculation uses a cubic map. The ordinary weighted inequality and its 4/5 constant are proved at the end of the paper. The computations supply bounded tests and do not replace these arguments. The manuscript is an AI-assisted research preprint without external peer review or formal proof verification.

## Reproduction

Build with pdfLaTeX twice from this directory. The main TeX file inputs ruzsa.tex. All Python tools use the standard library.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 -B check.py | cmp - results.json
python3 -B critical_audit.py | cmp - critical_audit.json
python3 -B physical.py | cmp - physical.json
python3 -B ruzsa_links.py | cmp - ruzsa_links.json
python3 -B finite-maxima/verify.py | cmp - finite-maxima/verification.json
c++ -O2 -std=c++20 finite-maxima/maximum.cpp -o /tmp/two-two-one-maximum
/tmp/two-two-one-maximum < finite-maxima/parents.txt | cmp - finite-maxima/maxima.txt
```

- check.py uses line_model.py and toric_field.py to construct the toric parents. It compares direct modular coefficients with quadratic and quartic fibers in 74,082 cases. The fields of orders 3, 5, 7, 9 and 11 have complete affine coverage through equivalent translates. The fields of orders 13, 17 and 19 have five selected reduced translates each. The Hasse bounds on small quartic products are loose; the exact fiber and critical polynomial identities provide separate tests.
- critical_audit.py checks the quotient derivative independently and enumerates all 339,088 rational moving-branch incidences at primes 3, 5, 7, 11, 13, 19, 31, 37, 41 and 61.
- physical.py checks both ordinary conventions in 4,598 toric affine parameter pairs. The 730,024 subsets per convention include complete affine coverage at orders 2, 3, 4, 5 and 7 and selected parameters at 8 and 9. It also tests the characteristic-two bijection on 55,254 physical triples.
- ruzsa_links.py checks quadratic and cubic fibers over every shift (H,D) at primes 5, 7, 11, 13, 17 and 19. It includes 403,848 finite fiber identities, the two normalized curve point counts, and an independent physical check of 270,976 ordered triples.
- finite-maxima/ uses the fixed parent representatives from the companion paper. The C++ census obtains both finite optimum distributions at 44,900 affine parameter pairs across 32 choices of family and order through 23. The separate Python search exhausts all 81,368 subsets at 1,902 parameter pairs through order five. Individual affine parameters can generate the same subset. These counts describe actual parameter coverage.

The principal directed the investigation. OpenAI Codex (GPT-6) developed the mathematics, code and text. Separate AI reviewers checked the row covers and continuum argument. The package is licensed under CC BY 4.0.
