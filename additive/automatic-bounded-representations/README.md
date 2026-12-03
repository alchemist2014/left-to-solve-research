# The growth of automatic sets with bounded additive representations

An infinite base-b automatic set with at most g unordered representations of each h-term sum has logarithmic growth of integer degree d, bounded by 1 + floor(log base h! of g). Repetitions of a summand are allowed. The least possible maximum at degree d is exactly (h!)^(d−1), in every base. The same exponent controls the most populated translated interval of a given length.

[Manuscript](paper.pdf) · [Alternative proof using cumulative cycle lengths](proof.md)

The standalone standard-library checker directly computes unordered sums, including ties. It checks 54,852 tuples over 56 finite examples in bases 2 through 8 and at orders 2 through 4. A separate check of the word permutations uses 18 boundary constructions. Replay the output from this directory with

```sh
python3 -I -B check.py | cmp - results.json
```

Run pdflatex twice on paper.tex to rebuild the paper. The results are written proofs with bounded computational evidence. The manuscript credits the classical regular-language decomposition, earlier automatic-set and Hilbert-cube arguments, and known translated-window estimates. It awaits external mathematical review.
