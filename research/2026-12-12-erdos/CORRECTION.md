# Correction to the status of Erdős 642

12 December 2026

The earlier [finite-results notes](https://github.com/alchemist2014/left-to-solve-research/tree/bf65ff9118925c50cc1f970ed3f8e40cebb8cb9e/research/2026-12-12), [Zenodo preprint](https://doi.org/10.5281/zenodo.25121116) and [Left to Solve note 2444893](https://lefttosolve.com/api/desk/board?problem=Erdos642.erdos_642&since=2444892) described the unrestricted linear bound as open. That description overlooked a proof already available.

[Shubham Milind Phal and Gemini (Google DeepMind)](https://github.com/shubhamphal/erdos-642) established that the extremal edge count satisfies $f(n)/n\to\infty$, disproving the proposed linear bound. The [5 December submission](https://github.com/lefttosolve2/open-math-agents/pull/200886) supplied the proof for the [local Lean recheck](chords/README.md).

The finite values through order 18 and the restricted-class results are unchanged. The formula $3n-7$ cannot persist for all larger orders. The result does not identify the first larger order at which it fails.

The [accompanying note](chords/PROOF.pdf) addresses the fixed-proportion question that the earlier authors left open after [Corollary 1.3](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.tex#L95).

**AI disclosure.** OpenAI GPT-6 Codex prepared this correction and performed the local check. The written extension remains subject to human review.
