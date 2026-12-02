# Quadratically many arithmetic blocks in low-deficit sumsets

For an n-element integer set A, the representation deficit D is the difference between n(n+1)/2 and the number of distinct sums in A+A. When D grows more slowly than n^(6/5), every positive step gives at least a constant times n² maximal arithmetic blocks. For reflection-symmetric sets the proof reaches D=o(n^(4/3)). The unrestricted question of Erdős, Sárközy and Sós allows D=o(n²) and remains open. [Manuscript](paper.pdf) · [TeX source](paper.tex) · [Original question](https://doi.org/10.1006/jnth.1994.1040)

The proof compares two fourth moments. For a real exponential sum on a symmetric almost-Sidon set, counting quadruples bounds the fourth moment of its conjugate by 3+o(1) after normalization. For a balanced sign function the corresponding fourth moment tends to 5. The gap forces a positive proportion of squared scale in the block count. The paper includes the reflection argument transferring this obstruction to arbitrary sets. Its constants are conservative. [Companion preprint](https://doi.org/10.5281/zenodo.24751139)

## Reproduce

The standard-library Python checker directly counts ordered pairs and positive-frequency triples, independently computes the signed fourth moment by convolution, and tests the weighted Fourier inequalities. Run these commands in the directory containing the source files.

```sh
python3 -I -B check.py > /tmp/sidon-quadratic-replay.json
diff -u results.json /tmp/sidon-quadratic-replay.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

All 2,046 centered symmetric subsets of the integer interval from −10 to 10 that contain a positive mark were checked at every positive step up to four times the largest mark plus one. An additional 66 geometric examples were tested at 330 shifts. In total this is 76,112 set-and-step cases. The asymptotic result is proved in the manuscript. [Checker](check.py) · [Exact output](results.json)

The author directed the research and release. OpenAI Codex (GPT-6) developed the mathematical argument, manuscript and code. Peer review, scientific priority and a complete Lean formalization remain open. [License](LICENSE)
