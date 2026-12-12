# Reproducing the derivative calculation

[Proof](DERIVATIVES.pdf) · [Markdown](DERIVATIVES.md) · [Checks](check_derivatives.py) · [Output](check_derivatives.log) · [Plot generator](spiral_plot.py)

The scripts use Python 3 and NumPy. The recorded run used NumPy 2.4.6. In this directory run

```sh
python3 -B check_derivatives.py | diff -u check_derivatives.log -
python3 -B spiral_plot.py | diff -u spiral.tex -
```

The script rotates away the phase linear in $k$ and uses the coordinate $y=Bz$. In the example $B=\sqrt n$. For each of $B=32,64,128,256$ it runs every integer $16\le m\le 2B$. It evaluates the Taylor polynomial through degree $4m+64$ on the predicted separating circle, estimating its winding number from 8,192 and 16,384 equally spaced samples. Newton iteration starts at the predicted site and uses the polynomial divided by its term of index $m$. The reported error is in the coordinate $m\log(y/(m e^{i\phi}))$ in the rotated plane. The two plots show 48 and 384 computed roots.

These diagnostics use floating-point arithmetic and sampled contours. They do not certify the tail or the winding number between samples. The proof of the infinite statement uses neither computation.

To rebuild the PDF using Pandoc and pdfLaTeX with TikZ, run

```sh
work=$(mktemp -d /tmp/derivatives.XXXXXXXX)
pandoc -f markdown+tex_math_single_backslash -s --wrap=none \
  -V geometry:margin=0.90in -V colorlinks=true -V fontsize=11pt \
  -H header.tex -t latex DERIVATIVES.md -o "$work/derivatives.tex"
pdflatex -output-directory="$work" -halt-on-error "$work/derivatives.tex"
pdflatex -output-directory="$work" -halt-on-error "$work/derivatives.tex"
```

**AI disclosure.** OpenAI GPT-6 Codex developed the construction and proof and produced the scripts and figure. The written argument awaits human review and has no Lean formalization.
