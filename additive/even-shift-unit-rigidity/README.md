# Short doubling runs in distinct modular subset sums at even shifts

For n coins with distinct subset sums modulo N=2ⁿ+2ˢ, assume N/2 is absent. A signed unit run of s+1 successive doubles extends through n−s coins with the same starting unit. A run of s coins suffices if at least two coins are odd. At shifts eight and ten, a three-coin or four-coin run, respectively, gives the three alternatives in Theorem 2. The result assumes a run in the original even cyclic group.

Cambie, Gao, Kim and Liu posed the even-shift question and described the two explicit perturbation models. Their full question without a short-run hypothesis remains open in this work. At small ranks where the specified extension length is already present, the assertion simply retains that prefix. [Authors' paper](https://doi.org/10.4064/aa231107-13-9) · [Earlier three-coin study](https://doi.org/10.5281/zenodo.24755784)

## Reproduction

The TeX source and compiled PDF are included. Run `pdflatex -halt-on-error paper.tex` twice to rebuild. To replay the finite checks from this directory using standard Python 3, run

```sh
python3 -I -B check.py | diff - results.json
python3 -I -B independent.py | diff - independent.json
```

The first checker constructs integer offset rows and independently enumerates 431 physical systems at twenty choices of parameters. The second checker recomputes the full cyclic subset-sum support at every stage of the finite shift-ten table. The written proof supplies the arbitrary-rank statements. See [verification report](verification.md) for assumptions, prior literature, and the boundary case.

## AI-use disclosure

The project director commissioned and directed the work. OpenAI Codex (GPT-6) developed the arguments, code and manuscript, with a separate Codex review and independent implementation. This preprint awaits external peer review. Original materials are licensed under CC BY 4.0.
