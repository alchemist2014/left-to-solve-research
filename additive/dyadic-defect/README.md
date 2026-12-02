# Dyadic rigidity and stable counts for distinct subset sums of small total

An envelope contains positive integer coins of distinct values. Suppose every choice of coins gives a different total. If there are twelve missing totals between zero and the total of the whole envelope, exactly 47 different sets of coin values are possible for each size of envelope from twelve coins onward.

The paper gives the classification for every fixed number of missing totals. It proves unconditionally a weighted form of the ordinary conclusion of Cambie, Gao, Kim and Liu’s Proposition 1.3 (preprint numbering). A residue-class pairing bounds the holes forced by a single coin. A variance inequality then identifies the largest coin, and applying the pairing to shorter prefixes controls the remaining coins. The unrestricted Erdős largest-element question stays open. [Source question](https://www.erdosproblems.com/1) · [Cambie, Gao, Kim and Liu](https://arxiv.org/abs/2308.03748)

For modular subset sums, the paper gives a strict improvement over the one-third threshold for dilations of the bounded-defect class. It gives a two-fifths bound for every system at shifts one and two in the stated dimensions, and an exact construction showing the order of the margin as the shift varies.

Read the [paper](dyadic-defect.pdf), [TeX source](dyadic-defect.tex), or [note on the research method](rh-method.md). The written proofs have had a second AI review. They have not been peer reviewed or formalized in Lean. Priority is unestablished.

## Reproduce the checks

Run `python3 check.py > replay.json` and compare it to [results.json](results.json) with `diff -u results.json replay.json`. The checker uses only the Python standard library. The JSON lists the size and total bounds of each exhaustive enumeration, the count at each tested defect, and the modular checks.
