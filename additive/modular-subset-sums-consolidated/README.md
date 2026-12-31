# Radius and enumeration of modular subset-sum sets near powers of two

**arXiv:** [arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO], 28 December 2026. DOI [10.5281/zenodo.25733837](https://doi.org/10.5281/zenodo.25733837).

This manuscript consolidates two previously archived papers on questions raised by Cambie, Gao, Kim and Liu. It distinguishes the number of occupied residues from the number of subsets whose residue has just one representation. It also gives the exact minimum largest coin at modulus 2ⁿ + 3 and a lower bound on the number of exact sets for each positive fixed shift with composite odd part. The proofs, finite certificates and author attribution belong to the two component publications. [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Original questions, Section 7](https://arxiv.org/abs/2308.03748)

The corrected radius archive contains the 2,048-coin construction, its exact ordered-collision count, the finite shift-three calculations and four subsidiary Lean statements. The second archive contains the divisor-chain enumerator and independent tests of its signed-unit orbits and even-shift lifts. Each record links its verification programs and exact outputs. [Corrected radius archive](https://doi.org/10.5281/zenodo.24755348) · [Counting archive](https://doi.org/10.5281/zenodo.24753024)

The eight-page PDF builds from the single TeX file. Run the following command twice in a clean directory with TeX Live and pdfLaTeX.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The author directed the project. OpenAI Codex developed the mathematical arguments, verification code and consolidated manuscript. The article is on arXiv: [arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO]. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
