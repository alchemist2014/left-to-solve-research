# Sharp decay of a binary carry and smaller coins for almost-distinct modular subset sums

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [License](LICENSE) · [Earlier modular subset-sum paper](https://doi.org/10.5281/zenodo.24734898)

For the randomized signed-binary lifts in the earlier paper, the worst probability that an individual carry survives L bits is exp[−(π²/4 + o(1))L/q²] whenever q → ∞, m is odd with m ∼ √q, and L/q² → ∞. The lower and upper estimates also agree for starts whose normalized residue stays in a fixed interior fraction of the interval.

Version 2 adds a block of wide lifts at the end of the randomized low bits. At modulus N = 2ⁿ + 1 and loss exp(−h), for every h → ∞ with h = o(n), the occupied-residue lower constant is √2/π and the unique-subset upper constant is 2/π in units of N√(h/n). At polynomial loss n⁻ᴬ this improves the earlier upper coefficient from (2/π)√(A+1/2) to 2√A/π in units of N√(log n/n). The optimal constant remains open.

For every fixed target fraction strictly between zero and one, the optimal largest coin has order N/√n. More generally, a sequence of radius caps allows a singleton fraction tending to one exactly when the caps divided by N/√n tend to infinity. [Version 1](https://doi.org/10.5281/zenodo.24751406) · [Question by Cambie, Gao, Kim and Liu](https://doi.org/10.4064/aa231107-13-9)

## Exact checks

Run the following with Python 3.10 or later from this directory. Each comparison checks the entire output file. No third-party Python packages are required.

```sh
python3 check.py > /tmp/carry-odd-moves.json && cmp /tmp/carry-odd-moves.json results.json
python3 check_bit_potentials.py > /tmp/carry-bit-potentials.json && cmp /tmp/carry-bit-potentials.json bit_potentials.json
```

The first program tests a positive upper barrier at odd moves. Floating point selects an integer witness, and its inequalities are checked by exact arithmetic for every carry, phase, sign and lift in the ranges recorded. The second program constructs rational upper and lower barriers, then tests the one-bit tilted inequalities at all odd and even carries within its specified ranges. Each program checks finite tilts. The limiting rate follows from the written proof. [Odd-move checker](check.py) · [Output](results.json) · [Bit-by-bit checker](check_bit_potentials.py) · [Output](bit_potentials.json) · [Sandbox replay receipt](verification.json)

The two new programs run with the same Python interpreter. Compare the complete outputs of `python3 terminal_check.py` and `python3 endpoint_check.py` to [terminal_check.json](terminal_check.json) and [endpoint_check.json](endpoint_check.json). The first tested 13,920 active-state and sign cases and 4,592 transition entries at three finite parameter choices. The second recovered all 3,252 ordered collisions across 240 finite configurations, including cases where the upper words agree. The limiting bounds have written proofs.

The author directed the project. OpenAI Codex (GPT-6) developed the arguments and programs and prepared the manuscript. A separate AI audit rederived the deterministic-time inequality and the interior lower comparison. Independent human review and priority remain open.
