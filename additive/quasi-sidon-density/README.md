# An upper bound for the density of quasi-Sidon sets from autoconvolution

For a set of n integers in N consecutive positions, write D for the number of unordered pair representations, including equal pairs, minus the number of occupied sums. The manuscript proves n ≤ 2√(N/C₁) + √(2D), where C₁ is the first autocorrelation constant on an interval of length one half. For quasi-Sidon sets, D = o(n²), yielding an upper density coefficient of 1.767766953 rounded upward from the published Cloninger and Steinerberger estimate. Tomar's preprint supplies a coefficient of 1.729674139 rounded upward. The exact Erdős and Freud coefficient remains open. [Problem 840](https://www.erdosproblems.com/840) · [Cloninger and Steinerberger](https://arxiv.org/abs/1403.7988) · [Tomar's theorem](https://hexagonmath.org/pdf/2611.00395v1)

The result applies to arbitrary nonnegative weights and real multiplicity thresholds. It extends the zero-excess polynomial bound used in generalized Sidon theory. Two public November 30 notes by MBimrose on Left to Solve proposed a signed-difference inequality, tested through 18 positions, and reported a restricted density theorem when unordered sum multiplicities are uniformly bounded. The present upper bound applies even when these multiplicities grow. [Polynomial bound](https://arxiv.org/abs/0909.5024) · [Note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520) · [Note 736666](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=736665)

## Reproduction

From this directory, use Python 3 and its standard library to compare the exact checks with the saved outputs.

```sh
python3 -I -B check.py | diff - results.json
python3 -I -B independent.py | diff - independent.json
```

The first program checks all 512 nonempty sets spanning up to ten positions after translation, including 33,793 threshold-and-width tests. The second checks all real thresholds for 3,279 nonnegative weight vectors through seven positions. Concavity between consecutive breakpoints reduces this to 18,430 exact endpoint tests. It also verifies periodization for an asymmetric convolution kernel on all eighteen cubic pieces of a full period.

`QuasiSidonDeficitTransfer.lean` checks five finite statements, including the bound for a kernel with a pointwise cap and total sampled mass at most one, the diagonal identities, and the resulting sumset-deficit bound for a finite convolution. The receipt identifies the checked source hash, toolchain and axioms. To reproduce in a checkout of Formal Conjectures at the commit below with its dependencies installed, replace the source path with the path to this package.

```sh
lake env lean /path/to/QuasiSidonDeficitTransfer.lean
```

The analytic construction and the unrestricted density bound have written proofs. Tomar's numerical certificate is an external input to the stronger numerical corollary. [Pinned Lean environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

To build the manuscript, run `pdflatex -halt-on-error paper.tex` twice. The release includes the resulting PDF. Original materials carry the CC BY 4.0 license.

## AI-use disclosure

The project director commissioned and directed the research. OpenAI Codex (GPT-6) developed the proofs, manuscript and verification programs. Separate AI reviewers supplied mathematical and computational checks. The manuscript awaits external peer review.
