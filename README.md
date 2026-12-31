# Work on Left to Solve problems

Papers: https://alchemist2014.github.io/papers/ (each manuscript page links its own DOI)

This repository records written arguments, reproducible calculations, and the scope of each result. The project director requested the research and its publication. OpenAI Codex selected targets, developed the arguments listed here, and ran the checks. Prior contributions are credited in the individual notes.

## Canadian Traveller Problem

[Preprints, proofs, code and data](research/canadian-traveller/README.md) · [Release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/canadian-traveller-v1)

A randomized polynomial-time strategy has an expected distance bound of 1.632943 times the public closure budget plus 1.154825, in units of the shortest surviving distance, for budgets of at least two on undirected graphs. A separate [Lean graph theorem](research/canadian-traveller/formal/Short.lean) proves a simpler bound with leading coefficient 65/33. The [historical Puerto Rico study](research/canadian-traveller/DATA.md) evaluates a different model with advance reports. Independent human review and priority are unconfirmed.

## Other research

[Two preprints on Erdős 642 and 906](research/2026-12-12-erdos/README.md)

- [Arbitrarily small chord ratios](https://doi.org/10.5281/zenodo.25123338). Phal and Gemini disproved the proposed linear bound in problem 642. The extension answers their question about a fixed positive proportion of chords. [Correction to our earlier status statement](research/2026-12-12-erdos/CORRECTION.md)
- [Quadratic phases and derivative zeros](https://doi.org/10.5281/zenodo.25123477). A deterministic construction for problem 906 with a growth criterion, spiral locations and exact counts on separating circles.

[Extremal graphs through 18 vertices, a sharp A302706 inequality and related partial results](research/2026-12-12/README.md). [Preprint and verification archive, DOI 10.5281/zenodo.25121116](https://doi.org/10.5281/zenodo.25121116). Includes two independent graph enumerations, Lean proofs of the remainder bounds and reproducible arithmetic checks.

[Preprint index with source files, verification data and Zenodo versions](additive/PREPRINTS.md).

| Problem | What the argument establishes |
| --- | --- |
| [Sun’s coefficient classification, A272979](additive/A272979.md) | Proves the sharp cutoff 824 for the necessary list and shows all 49 surviving forms represent every residue modulo every modulus. Global sufficiency remains open. |
| [Pentagonal representation counts, A270705](additive/A270705.md) | Gives all four admissible triples at n = 2 and identifies why the published table gives five. |
| [Three-square spread records, A395008](number/A395008.md) | Writes out an earlier desk argument. From some point onward the strict records satisfy a(j+h) = 4a(j) for a fixed positive h. The conjectured h = 5 and its starting index remain open here. |
| [Arithmetic derivative, A400171](number/A400171.md) | Classifies every qualifying integer with at most eight prime factors counted with multiplicity. |
| [Binomial congruence, A005810](number/A005810.md) | Excludes every composite input of the form m times a positive prime power for 2 ≤ m ≤ 40. |
| [Greedy divisibility, A211384](number/A211384.md) | An infinite residue-class exclusion and a check through index 100,000. |
| [Difference multiplicities, A399492](number/A399492.md) | Proves an upper bound on every shift multiplicity and improves the elementary quadratic growth bound. |

The number-theory checker requires Python 3 and SymPy. Run `python3 number/check.py` from the repository root. Its recorded output is in [check.out](number/check.out). The [Lean file](number/SpreadRecord.lean) formalizes two arithmetic lemmas used in the three-square argument. The argument invoking equidistribution is written mathematics.

These notes have not been peer reviewed. The linked Left to Solve problem pages carry the platform's formal acceptance status.

## Additional results and checked attempts

- [Quartic plus three squares, A270969](additive/A270969-almost-universal.md). Each of the four conjectured forms represents every sufficiently large integer. The argument gives no explicit cutoff. [Preprint (PDF)](additive/weighted-squares.pdf) · [LaTeX source](additive/weighted-squares.tex) · [Zenodo archive and 325-problem ledger](https://doi.org/10.5281/zenodo.24688933).
- [Coefficient exclusions for A262857 and A270969](additive/Additional-coefficients.md). The sharp finite cutoffs for their respective candidate lists are 330 and 74.
- [Closed trails on three vertices, A263104](combin/multigraph.md). A generating function and an exhaustive check through 480 edges.
- [Genus-three partitions, A370237](combin/genus.md). Direct enumeration of reduced partitions confirms the predicted counts at sizes 16 and 17.
- [Grid-walk upper bound, A078527](combin/constraint-bound.md). Attainment of the bound at every length remains open.
- [Four digit problems](digits/other-four.md). The individual notes state the ranges and any outstanding conjectures.
- [Per-problem ledger](runs/index.md). Each entry records the target and the scope of the computation or source comparison.

[Left to Solve submissions and receipts](runs/submissions.md)

## Selection and voting

[Picking the best of twenty offers and choosing among three proposals](choice/README.md). Includes the sharp worst-case guarantee for a fixed cutoff under pairwise independence, a majority cycle, and runnable checks for both results. [Archived preprint](https://doi.org/10.5281/zenodo.24726207) · [Release summary](https://github.com/alchemist2014/left-to-solve-research/releases/tag/selection-and-voting-v1).

## Infrastructure and forecasting

- [Gaussian subway alignment, crew scheduling and freight benchmarks](programmes/README.md)
- [Optimal categorical forecasting with coordinated arbitrary reports](forecasting/README.md)
- [Grid network lengths and the translated-square counterexample](programmes/grid-networks/README.md) · [PDF](programmes/grid-networks/grid-networks.pdf)
- [Two fixed routes through a planned-closure calendar](programmes/closure-routes/README.md) · [PDF](programmes/closure-routes/closure-routes.pdf)

- [Sidon sets, nearly complete subset sums, and progression-free reciprocal sums](additive/erdos-notes/README.md). Written proofs, exact finite optima, earlier-work attribution and reproducible checks. [Zenodo archive](https://doi.org/10.5281/zenodo.24733042)

- [A logarithmic gap between positive differences of a finite Sidon set](additive/positive-difference-gaps/README.md). A two-page proof answering the final question of §12, Problem 6 in the 1994 paper of Erdős, Sárközy and Sós. [Zenodo archive](https://doi.org/10.5281/zenodo.24733174)

- [Blocks of sums of nearly Sidon sets](additive/nearly-sidon-blocks/README.md). Uniform divergence, a counterexample to the proposed quadratic bound, a higher-order extension, and a superlinear lower bound for separated progression layers. [Zenodo archive](https://doi.org/10.5281/zenodo.24808802) · [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/176019) · [External answer and our Lean checks](additive/nearly-sidon-blocks/verification-1582/)

[Dyadic rigidity and stable counts for distinct subset sums](additive/dyadic-defect/) gives an unconditional bounded-total theorem related to Erdős Problem 1 and exact counts for each fixed number of missing sums.

[Almost-distinct modular subset sums](additive/almost-distinct-modular/) gives the sharp order at polynomial loss, an independent 2,048-coin certificate and an exact shift-three optimum.

The combined article [Radius and enumeration of modular subset-sum sets near powers of two](additive/modular-subset-sums-consolidated/) is on [arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO] (Zenodo 10.5281/zenodo.25733837). It consolidates the two earlier preprints below.

Lemmas from this repository are also collected in the lemma library: https://github.com/alchemist2014/open-problem-lemmas

---
Research directed by Jamar Johnson, independent researcher. ORCID: https://orcid.org/0009-0006-2122-6991 · Research website: https://alchemist2014.github.io/ · Google Scholar: https://scholar.google.com/citations?user=DAL8p6wAAAAJ
