# Structure, radius and enumeration of exact modular subset sums with a dyadic chain

For odd t≥1, write N=2ⁿ+t. If an n-coin set with distinct subset sums contains a signed doubling run of length h with 2ʰ>t, its entire sign/dilation class has a bounded description via odd coefficients and an exact finite carry test. For 2ʰ>2t its largest centered coin exceeds N/3 by at least 2ʰ/[12(t+1)]. The paper determines the asymptotic count of all qualifying residue subsets and the eventual number of equivalence classes at prime shifts. [Manuscript](paper.pdf) · [LaTeX source](paper.tex)

At t=5 and 7, the classes admitting a three-coin signed run are exactly the three and seven families already exhibited by Cambie, Gao, Kim and Liu. A hypothetical further class at these shifts would have no three consecutive signed doubles. The corresponding class counts at 11 and 13 are 25 and 43. The general unrestricted radius and classification problems remain open. [Original question](https://arxiv.org/abs/2308.03748) · [Associated unrestricted counting counterexample](https://doi.org/10.5281/zenodo.24753024)

## Reproduction

The four Python 3 programs use the standard library. Each program's standard output can be compared byte for byte with its saved JSON.

~~~sh
python3 -I -B ranks.py | diff - ranks.json
python3 -I -B independent_ranks.py | diff - independent_ranks.json
python3 -I -B carry_words.py | diff - carry_words.json
python3 -I -B independent_words.py | diff - independent_words.json
latexmk -pdf paper.tex
~~~

- The structural checker covers 4,403 exact small residue subsets, 391 bounded multiplier forms, 1,173 rank rescalings and 33,196 signed unit radius cases. [Code](ranks.py) · [Results](ranks.json)
- The independent rank checker covers 61,038 labelled candidates, 954 compressions and 237,007 scaled radius instances. [Code](independent_ranks.py) · [Results](independent_ranks.json)
- The carry checker compares acceptance to real subset sums on 15,029 words and enumerates positive carry partitions at every odd shift through 31. [Code](carry_words.py) · [Results](carry_words.json)
- The independent word checker performs 203,614 modular word tests, checks the leading-constant factorization at 15 shifts and verifies 2,089 prime-shift orbit instances. [Code](independent_words.py) · [Results](independent_words.json)

The author directed the research. OpenAI Codex (GPT-6) developed the arguments, performed separate adversarial reviews and wrote the code and manuscript. The written proofs and bounded exact computations await independent human review. All four outputs were replayed in a read-only, network-isolated process. [Verification receipt](verification.json) · [License](LICENSE)
