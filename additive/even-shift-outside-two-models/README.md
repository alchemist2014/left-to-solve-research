# Exact modular subset sums outside two binary perturbation models at even shifts

For every fixed even shift **t ≥ 12**, every sufficiently large rank **n** admits an n-coin system modulo 2ⁿ+t with distinct subset sums, at least two odd coins and no coin of order two. This system is inequivalent to both explicit Section 7 constructions of Cambie, Gao, Kim and Liu under independent signs and a common unit multiplier.

Twelve is sharp in the class containing a signed unit binary run of length n−3. The proof at shifts 4, 6, 8 and 10 uses this hypothesis. The original question also allows the broader informal notion of a perturbation. These constructions retain n−3 unmodified powers of two. [Original paper](https://doi.org/10.4064/aa231107-13-9) · [Authors' preprint](https://arxiv.org/abs/2308.03748)

## Read and reproduce

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Sandbox verification receipt](verification.json)

Run these commands in this directory with Python 3.10 or later. The programs use only the standard library.

```sh
python3 check.py | diff - results.json
python3 threshold.py | diff - threshold.json
python3 check_threshold_orbits.py | diff - threshold-orbits.json
```

- The first checker tests 240 constructions over 108 pairs of shift and rank by enumerating cyclic subset sums. It compares the examples to 68,969 first-model classes summed over those pairs.
- The second checker enumerates the endpoint inequalities at even shifts 2 through 12.
- The third checker tests injectivity directly with cyclic bitsets at ranks 10 and 11 for those six shifts. It checks 7,196 endpoint triples omitting the order-two coin and having multiple odd coins. Of the 136 exact triples, four lie outside the first model, all at shift 12.

Build the PDF with `latexmk -pdf paper.tex`. The manuscript, programs and data are released under [CC BY 4.0](LICENSE). The author directed the research. OpenAI Codex developed the proof, drafted the manuscript and implemented the checkers. The verification combines a written argument with bounded exact computation. Human peer review remains open.
