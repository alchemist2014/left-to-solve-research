# The optimal coin radius for subset sums modulo a power of two plus one

The manuscript determines how to minimize the largest positive coin when all subset sums of an n-coin system must be distinct modulo 2ⁿ+1. The exact search runs through the doubling orbits at the odd part of n. A coprimality test selects the first orbit that lifts to the required full denominator. [Paper](paper.pdf) · [TeX source](paper.tex)

The normalized minimum has upper limit 5/12 and lower limit the Thue-Morse constant. The full set of subsequential limits, their limiting frequencies and a computable periodic remainder on each fixed two-adic valuation class are proved in Theorem 3. Only powers of two lie below the Thue-Morse constant. At valuation five the optimum occurs at parent rank 2, 3, 5 or 7. Each occurs, and the largest required rank is seven.

Cambie, Gao, Kim and Liu classified the admissible systems as signed unit dilates of binary powers. Liu and collaborators supplied the unrestricted odd-degree leaders used in the selection step. The symbolic period doubling and its Thue-Morse extremals have earlier dynamical proofs. The manuscript studies the prescribed-denominator arithmetic optimization and its distribution over ranks. [Cambie, Gao, Kim and Liu](https://doi.org/10.4064/aa231107-13-9) · [Liu et al.](https://arxiv.org/abs/1803.02731) · [Allouche, Clarke and Sidorov](https://arxiv.org/abs/0803.4439)

## Reproduce

Use Python 3 with the standard library. Running `python3 -B optimal.py 84` returns the exact radius, winning odd-degree leader and parent rank. It constructs integers with about n bits. For a large odd d at valuation five, `compact.py` returns the rank and offset without constructing the full modulus. Running it with another valuation assumes that the corresponding Fermat number has exactly two distinct prime factors.

| Command | Output | Verification |
| --- | --- | --- |
| `python3 -B audit.py` | [audit.json](audit.json) | Independent direct census of 275,417 signed unit orbits through rank 23 against the solver. The comparison with a 256-bit interval enclosing the Thue-Morse constant covers 193 ranks, with 18,787 orbit entries checked. |
| `python3 -B lift.py` | [lift.json](lift.json) | Exact initial-segment equality across all even ranks through 22 and 445 odd-degree/valuation gcd cases. |
| `python3 -B depth.py` | [depth.json](depth.json) | 1,932 protected-word cases, every offset in the finite window, and the modular certificate and witness for rank seven. |
| `python3 -B remainder.py` | [remainder.json](remainder.json) | 12,285 exact rational tests of the slope and the stable remainder at fixed valuation and offset. |
| `python3 -B orbits.py` | [orbits.json](orbits.json) | Independent folded-unit scan through rank 20 and 70,143 entries of explicit witnesses at odd ranks through 513 and dyadic ranks through 2,048. |
| `python3 -B compact.py 5 645 1561197169 7028737437` | [compact.json](compact.json) | Examples attaining each of the four possible ranks at valuation five. |

Compile twice with `pdflatex paper.tex`. The author directed the research. OpenAI Codex developed the proofs, programs and text and performed separate AI-assisted verification. External mathematical review is pending. [License](LICENSE)
