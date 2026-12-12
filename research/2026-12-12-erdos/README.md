# Small chord ratios and the zeros of high derivatives

Two preprints, 12 December 2026. Both address questions with earlier public answers. The focus here is on extensions.

## Graphs of unbounded average degree with arbitrarily small chord ratios

[Zenodo 25123338](https://doi.org/10.5281/zenodo.25123338) · [Paper](chords/PROOF.pdf) · [Source and checks](chords/README.md) · [Correction to the finite-results notes](CORRECTION.md)

[Phal and Gemini](https://github.com/shubhamphal/erdos-642) gave a negative answer to [Erdős 642](https://www.erdosproblems.com/642). They left open whether a sufficiently large fixed minimum degree forces some cycle to have a fixed positive proportion of chords. The graph preprint gives a negative answer to this further question.

For every $D,\epsilon>0$, every sufficiently large $n$ admits an $n$-vertex bipartite graph with at least $Dn$ edges in which every cycle and simple path has at most $\epsilon$ times its vertex count in chords. The bound for vertex-disjoint cycles includes edges between the cycles. The earlier disproof and divergence statement were rechecked in Lean. Only three arithmetic steps of the extension were checked in Lean.

## Quadratic phases and the zeros of high derivatives in Erdős problem 906

[Zenodo 25123477](https://doi.org/10.5281/zenodo.25123477) · [Paper and plots](zeros/DERIVATIVES.pdf) · [Source and checks](zeros/README.md)

The example $f(z)=\sum_{k\ge0}\exp(\pi i\sqrt{2}\,k^2)z^k/\sqrt{k!}$ has a zero of every sufficiently high derivative in each nonempty disk. This gives a deterministic construction for [Erdős 906](https://www.erdosproblems.com/906). Prior constructions include the [problem discussion](https://www.erdosproblems.com/forum/thread/906), [Hou](https://arxiv.org/abs/2607.20816), [He](https://github.com/FDmd233/lean4-math-showcase/tree/main/projects/erdos-906-sparse-fock) and [Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00759v1).

The paper gives a sharp growth criterion and locates zeros individually on a spiral. For the example, the number of zeros of the $n$th derivative in $|z|\le r$ is $r\sqrt n+O_R(1)$ uniformly on $0\le r\le R$. The written argument is independent of the accompanying 900 finite numerical tests. It has no Lean formalization.

**AI disclosure.** OpenAI GPT-6 Codex developed the written arguments and prepared the verification materials. The project director requested the research and its publication. Both preprints await independent human review. No historical priority is claimed.
