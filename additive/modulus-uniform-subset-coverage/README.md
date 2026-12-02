# Almost-distinct subset sums for a varying modulus

For every integer modulus at least 2²⁰⁴⁸, the explicit 2,048-coin construction has largest coin at most **5.2631579% of the modulus** and gives at least **99.9999644982%** of all subsets a uniquely represented sum. The percentages are rigorous bounds rounded outwards. [Manuscript](paper.pdf) · [Coin list for N = 2²⁰⁴⁸ + 1](coins2048-plus-one.txt.gz)

More generally, write P = 2ⁿ and allow loss exp(−h), with h → ∞ and h = o(n). The largest coin can be at most (2/π + o(1)) N√(h/n) for every N ≥ P. For N below P and comparable to P the construction loses at most P−N additional occupied residues and 2(P−N) additional singleton subsets. Near capacity the best leading constant is still open. The proof transfers earlier estimates on integer carries to moduli chosen independently of the construction. [Original question](https://doi.org/10.4064/aa231107-13-9) · [Terminal carry estimate, version 2](https://doi.org/10.5281/zenodo.24760669)

## Reproduction

Python 3.10 or later suffices. The generator prints the coins in bit order, one decimal integer per line.

```sh
python3 -I -B coins2048.py --offset 1 > coins.txt
gzip -dc coins2048-plus-one.txt.gz | cmp - coins.txt
python3 -I -B certificate2048.py | cmp - certificate2048.json
python3 -I -B independent2048.py | cmp - independent2048.json
python3 -I -B check.py | cmp - results.json
```

Use `--offset 0` for 2²⁰⁴⁸ or `--modulus N` to specify any decimal integer N ≥ 2²⁰⁴⁸. The example digests use SHA-256 of the uncompressed decimal lists with a final newline. The two 2,048-bit certificates propagate exact integer counts in opposite directions. This checks a bound over all binary words without materializing the 2²⁰⁴⁸ subsets. The general-purpose checker separately tests interval projection, modulus selection, enlarged high-bit edits and collision reconstruction at finite parameters. [Exact example data](example_coins.json) · [Projection and edit checks](results.json)

## AI-use disclosure

The author directed this research. OpenAI Codex (GPT-6) developed the arguments and code and conducted separate mathematical audits. The finite probability bounds have independently written exact implementations. The asymptotic results have written proofs and await external peer review.
