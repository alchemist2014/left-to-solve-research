# A negative answer to the modular subset-sum counting question of Cambie, Gao, Kim and Liu

**Combined article:** This preprint is continued by [Radius and enumeration of modular subset-sum sets near powers of two, arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO] (Zenodo 10.5281/zenodo.25733837).

Let N=2ⁿ+t for a fixed positive shift t. Cambie, Gao, Kim and Liu asked whether the number of n-element residue subsets having distinct subset sums is at most a constant depending on t times N^(2+v₂(t)). The paper gives a negative answer for every shift with composite odd part. The smallest example is t=9. [Manuscript](paper.pdf) · [LaTeX source](paper.tex)

For odd composite t the proof constructs at least a constant times n^(Ω(t)−1) distinct sign/dilation classes, each containing 2^(n−1) φ(N) actual residue subsets. Here Ω counts prime factors with multiplicity. Their Appendix B, Claim B.2, gives the four-initial-coin instance at shift nine. This work varies the split, then uses several consecutive divisor blocks, distinguishes the resulting classes by their doubling graphs and counts every signed unit image. Repeated lifting gives the claimed even shifts. The remaining open questions include optimal counts and the behavior at odd prime shifts beyond the earlier classifications. [Original paper](https://doi.org/10.4064/aa231107-13-9) · [Preprint with Section 7 and Appendix B](https://arxiv.org/abs/2308.03748)

## Exact reproduction

Both checkers use Python 3 and its standard library. Their outputs were replayed in a read-only, network-isolated environment.

~~~sh
python3 -I -B check.py | diff - results.json
python3 -I -B independent_check.py | diff - independent.json
latexmk -pdf paper.tex
~~~

- The discovery checker tested 5,304 divisor-chain sets, three disjoint classes containing 79,872 signed dilates altogether, and two successive even lifts. [Checker](check.py) · [Exact data](results.json)
- A separate implementation verified 3,454 divisor-chain compositions, 100 complete sign/unit orbits containing 1,264,896 residue subsets, and 22,230 iterated parity lifts. [Checker](independent_check.py) · [Exact data](independent.json)
- The verification receipt gives source and output digests. [Receipt](verification.json) · [License](LICENSE)

The author directed the research. OpenAI Codex (GPT-6) developed the mathematical arguments, implemented the checkers and drafted the manuscript. Separate AI reviewers audited the proofs and earlier work. The proof and finite checks are available for independent human criticism. Scientific priority and human refereeing remain open.
