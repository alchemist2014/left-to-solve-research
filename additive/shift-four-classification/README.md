# Classification, count and optimal radius for distinct subset sums modulo a power of two plus four

At ranks n≥6 and at n=4, every exact n-coin set modulo 2ⁿ+4 either contains the element of order two, has a single odd coin, or is equivalent to one of two explicit binary sets. Add one to the final power of two or to each of the last two. Equivalence permits independent signs and a common unit multiplier. Rank five adds one class, represented by the exceptional set {1,6,11,13,15} published by Cambie, Gao, Kim and Liu. Their paper poses the even-shift question and gives the terminal constructions. The contribution of this manuscript is the proof of exhaustion, the exact counts and the optimal centered radius. [Original paper](https://doi.org/10.4064/aa231107-13-9)

For m=n−2, H=2ᵐ and Q=H+1 the ordinary count is (6H²+2H)Hφ(Q)/(2m)+2ⁿφ(Q) at n=4 and every n≥6. At n=5 add 64. The counts at ranks one through seven are 5, 18, 72, 480, 3,456, 51,200 and 399,872.

For n≥4 the minimum possible largest centered coin is 17·2ⁿ/48+4/3 at even n and 19·2ⁿ/48+4/3 at odd n coprime to three. At n≡3 mod 6 it is (77·2ⁿ+512)/192. At ranks one through five the respective radii are 1, 2, 4, 7 and 14. The exceptional rank-five orbit has centered maxima 15 and 17.

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Sandbox replay receipt](verification.json)

## Reproduction

The Python programs use only the standard library. The independent physical radius scan uses a C++17 compiler. Run them from this directory.

```sh
python3 check.py | diff - results.json
python3 independent.py | diff - independent.json
python3 project_four.py | diff - project_four.json
python3 radius.py | diff - radius.json
python3 trial17.py | diff - trial17.json
c++ -O2 -std=c++17 radius_independent.cpp -o /tmp/shift-four-radius-check
/tmp/shift-four-radius-check | diff - radius_independent.tsv
latexmk -pdf paper.tex
```

The first program enumerates all centered exact systems at ranks one through seven using cyclic bitsets, then counts every orientation. The second uses signed differences to verify the counts at ranks four through seven, including the intersection of the recursive families. It also tests 6,454 binary-carry witnesses for 250 divisor instances through core rank 36. The third verifies the structural projection on centered exact systems up to rank six by direct projection. The radius scan compares all physical unit orientations of the two explicit families and both recursive branches at ranks four through seventeen. The C++ implementation extends that scan through rank 22. A separate Python checker tests the explicit attaining unit on all 167 ranks congruent to three modulo six from 9 through 1005.

The author directed the research. OpenAI Codex developed the proof, implemented independent checks, conducted a separate mathematical review and drafted the manuscript. The proof is written and has bounded exact computational verification. Human peer review is pending. [License](LICENSE)
