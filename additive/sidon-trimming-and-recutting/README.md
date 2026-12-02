# Trimming and recutting near-maximum Sidon rulers

For each power of two q ≥ 8 and each 4 ≤ k ≤ q there is a Sidon ruler with q+1 marks and diameter D asymptotic to q² such that every window shortened by k positions loses at least ⌊log₄ k⌋ marks. A cyclic translation using the parent modulus q²+q+1 keeps every mark while shortening the span by at least k. The paper determines the least modulus above D at which any shortening can occur. A second construction for shortening by three loses exactly two marks in its best window. [Paper](paper.pdf) · [LaTeX source](paper.tex)

The general question about the maximum cardinality of all Sidon sets in two successive intervals remains open. The paper credits the prescribed-trace Singer construction of Blázsik and colleagues, Cohen's trace theorem, the existing Frobenius and largest-gap methods, and the earlier use of small distances in the real-chamber problem. The research director oversaw the work. OpenAI Codex (GPT-6) developed the arguments, programs and manuscript. A separate AI review checked the proofs and ran a small difference-packing search.

## Reproduction

The package contains three Python 3 programs with no external dependencies. Run each program from this directory and compare its standard output to the exact data.

```sh
python3 -I -B check.py | diff - results.json
python3 -I -B independent.py | diff - independent.json
python3 -I -B intermediate_moduli.py | diff - intermediate_moduli.json
latexmk -pdf paper.tex
```

- The finite-field construction checks 17 orders, 486 choices of the growing window parameter and 44,382 window positions. [Code](check.py) · [Output](results.json)
- A separate small search constructs ordinary and cyclic witnesses by testing differences directly at orders 2, 3, 5 and 8. [Code](independent.py) · [Output](independent.json)
- The intermediate-modulus checker enumerates every normalized perfect design containing 0 and 1 at moduli 3, 7, 13, 21, and 31. It checks all 1,830 intermediate placements across 94 parent cuts. Each cyclic translation is equivalent up to an ordinary translation to one of its marked cuts. [Code](intermediate_moduli.py) · [Output](intermediate_moduli.json)

The saved inputs and outputs were replayed in a read-only, network-isolated process. The receipt lists SHA-256 digests. The results have written proofs and bounded exact checks. Human peer review and independent confirmation of scientific priority are open. [Verification receipt](verification.json) · [License](LICENSE)
