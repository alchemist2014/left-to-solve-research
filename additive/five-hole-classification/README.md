# Exact binary subset sums modulo powers of two plus five

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [License](LICENSE)

For every sufficiently large (n), the exact (n)-coin systems modulo (N=2^n+5) form three classes up to independent signs and a common unit multiplier. Begin with the binary powers, then choose one of three modifications.

1. Keep all coins unchanged.
2. Increase the largest coin by one.
3. Increase each of the two largest coins by one.

Each class contains (2^{n-1}\varphi(N)) ordinary residue subsets. Every system has a signed binary run of length at least (n-2) and a coin of least absolute magnitude at least (N/3). The three candidate classes and the exact-radius question appear in the work of Cambie, Gao, Kim and Liu. The proof establishes exhaustiveness at shift five for all sufficiently large orders. Its compactness argument leaves the starting order unspecified. [Original paper](https://doi.org/10.4064/aa231107-13-9) · [Authors' preprint, Appendix A and Conjecture 1.1](https://arxiv.org/abs/2308.03748)

## Verification

The C++17 checker enumerates normalized five-hole profiles for (3\le n\le14), including cases in which both displacements are nonunits. Two finite fields provide exact necessary tests for each candidate. For (5\le n\le14), the only passing profiles are those of the three models. A direct enumeration at (n=4) examines all 210 choices of four distinct centered coin values and verifies the 18 exact sets. The independent torsion checker works in the 60th cyclotomic field and checks all 3,600 pairs there, plus explicit hole witnesses. The classification for arbitrarily large orders rests on the mathematical proof.

- [Profile sieve](check.cpp) and [results](results.json)
- [Small-order enumeration](small_order.py) and [results](small_order.json)
- [Independent algebraic checker](independent_check.py) and [results](independent_results.json)

Run these commands in the package directory. The first command requires a C++17 compiler. The Python programs use the standard library.

```sh
c++ -O3 -std=c++17 check.cpp -o check
./check 14 > replay.json
diff -u results.json replay.json
python3 -I -B small_order.py > small-replay.json
diff -u small_order.json small-replay.json
python3 -I -B independent_check.py > independent-replay.json
diff -u independent_results.json independent-replay.json
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The author directed the research. OpenAI Codex developed the mathematical arguments, manuscript and programs, with separate AI-assisted adversarial checks. The paper credits Cambie, Gao, Kim and Liu for the candidate models, Glaudo and Kravitz for reconstruction, Lam and Leung for the short vanishing-sum theorem, and Nazarov for the exponential-polynomial inequality. External peer review and scientific priority remain open.
