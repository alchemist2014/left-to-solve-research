# How small can the largest coin be when almost all modular subset sums are distinct?

**Combined article:** This preprint is continued by [Radius and enumeration of modular subset-sum sets near powers of two, arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO] (Zenodo 10.5281/zenodo.25733837).

**Correction to the background, December 2, 2026.** The earlier release described the classical integer distinct-subset-sums conjecture as open. The FrontierMath Erdős benchmark records a Lean disproof. This paper studies the modular question posed by Cambie, Gao, Kim and Liu. [External disproof and provenance](https://github.com/tadamcz/erdos1)

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Source question, Section 7](https://arxiv.org/abs/2308.03748)

With modulus N = 2ⁿ + 1, the one-third bound fails as soon as the condition is weakened to allow a vanishing fraction of collisions. For each fixed A > 0 and all sufficiently large n, the optimal order of the largest coin at loss at most n⁻ᴬ is N√(log n / n). The constants may depend on A. Our upper bound even counts the subsets whose sum has a unique representation. The lower bound adapts the source paper’s first Fourier coefficient argument.

The proof chooses signed binary weights, adjusts a few high bits, and counts the low-bit carries through which two words could collide. At an odd carry a normalized residue takes a fair random-walk step. Its return time gives the upper bound. Averaging proves that suitable fixed coin sets exist. The source gives an explicit finite witness certified separately from this existence argument. For exactly distinct sums modulo 2ⁿ + 3 the paper gives a second result, including all optimizing multipliers.

The same asymptotic order holds for every fixed integer shift. For shift one the manuscript gives explicit lower and upper leading constants. Equality of those constants remains open.

## Replay

Run the following in this directory with Python 3.10 or later. The Gaussian bit-vector check at n = 28 needs several hundred MB of free memory.

```sh
python3 check.py > /tmp/almost-modular-replay.json
diff -u results.json /tmp/almost-modular-replay.json
python3 gaussian_and_exact.py > /tmp/almost-modular-exact-replay.json
diff -u gaussian_and_exact.json /tmp/almost-modular-exact-replay.json
python3 independent_check.py > /tmp/almost-modular-independent.json
diff -u independent.json /tmp/almost-modular-independent.json
```

[Main checker](check.py) · [Recorded certificates](results.json) · [Exact-case and Gaussian checker](gaussian_and_exact.py) · [Exact-case results](gaussian_and_exact.json)

Each fixed-word certificate uses exact integers. The bad-fraction field is an upper bound in millionths from a union bound, rounded upward. Values above one million are uninformative at that dimension. For 2,048 coins and q = 7, the upper bound is one millionth. A second implementation counts all ordered collisions and certifies a nonunique fraction below one in ten billion. The largest coin is about 0.14336286272321427N. The checker also exhausts all subsets at 16, 17, and 18 coins, all unit sign classes for the second theorem at 3 through 17 coins, and all normalized candidate sets at 3 through 5 coins. The proofs received independent AI review. Lean 4 checks the finite-fiber comparison, carry telescoping, injectivity of the odd-weight word encoding modulo a power of two, and uniqueness of a word when the low carry clears. The formal supplement proves the finite survivor bound and an exact shift-three witness. Its unrestricted radius theorem relies on the published classification as an explicit hypothesis. The asymptotic arguments have written proofs and await peer review. [Formal supplement](lean/README.md) Priority is unestablished. [Finite-fiber and carry lemmas](CarryLemmas.lean) · [Encoding and collision lemmas](ModularEncoding.lean) · [Axiom and toolchain report](lean-verification.md) · [Independent certificate](independent.json)
