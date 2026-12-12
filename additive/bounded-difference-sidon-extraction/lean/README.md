# Sidon extraction from half of a reflection fiber

The first paragraph of “Regularization by reflections” in [the bounded-difference extraction manuscript](../paper.tex) assumes that each positive difference has at most two ordered representations. The stronger bound of three below follows from the same reflection argument. Its priority has not been investigated.

Let $A$ be a finite integer set, $R_s$ the elements $x$ in $A$ whose reflections $s-x$ also lie in $A$, and $B$ the half of $R_s$ with $2x\le s$. For every $d>0$, each start $x$ of a difference $d$ in $B$ provides two distinct starts in $A$, namely $x$ and $s-x-d$. The first satisfies $2x<s$ and the reflected start satisfies $2(s-x-d)\ge s$. Reflection is injective in $x$, so the two lists are disjoint and $2d_B(d)\le d_A(d)$. Also $R_s$ is covered by $B$ and its reflection, hence $|R_s|\le 2|B|$.

If all positive differences of $A$ have multiplicity at most three, all positive differences of $B$ have multiplicity at most one. Two representations $a+(t-a)=b+(t-b)$ with $a<b\le t-b$ would produce distinct starts $a,t-b$ for the same positive difference $b-a$. This includes the case $2b=t$. Thus $B$ is Sidon. The threshold three is exact for this particular choice of subset. At threshold four, take $A=\{0,1,2,3,4\}$ and $s=4$. Then $B=\{0,1,2\}$ and $0+2=1+1$.

Six formal statements in [SidonReflection.lean](SidonReflection.lean) certify the half-fiber size, the doubled difference count, uniqueness of unordered sums from uniqueness of differences, the manuscript's cap-two extraction, the cap-three extension, and the cap-four counterexample. The paper's asymptotic extraction and extremal upper bounds remain outside the formalization.

In Lean 4.33.1 with the Mathlib revision recorded in [the axiom report](receipt.json), run `lake env lean SidonReflection.lean`. The project also checked the source against the [frozen statements](frozen.headers) in a read-only sandbox. OpenAI Codex developed the formalization and checks under the contributor’s direction.

An independent enumeration tested every subset of the integers from 0 through 12 and every center from 0 through 24. All 204,800 parent and center pairs obeyed the doubled difference bound. The 107,725 pairs with input cap at most three all gave Sidon subsets. [Python checker](check_reflections.py) · [Exact counts](check_reflections.json)

## Follow-up on reflection fibers

A [subsequent paper](https://doi.org/10.5281/zenodo.25128416) determines the exact largest B₂[g] subset of each fiber at difference cap 2g+1. For a fiber containing m points it has size min(m, floor(m/2)+g). The [Lean proof](../../symmetric-extraction/lean/SymmetricExtraction.lean#L835) treats all positive g. This leaves the unrestricted order problem open.

## Keeping exterior points

At positive-difference cap two, one can retain exactly one representative from each noncentral reflection pair and at least √k/14 points from the k exterior points in one Sidon set. [Paper](https://doi.org/10.5281/zenodo.25128825) · [Formal collision and numerical lemmas](../../reflection-gain/lean/ExteriorGain.lean). The probability argument has a written proof.

## Earlier observation and subsequent result

At difference cap two the reflection fiber is a symmetric Sidon set. [Forey, Fresán and Kowalski, Section 1](https://people.math.ethz.ch/~kowalski/algebraic-sidon-sets.pdf#page=1) already observe that choosing one point from each noncentral pair of such a set yields a Sidon subset. A [subsequent paper](https://doi.org/10.5281/zenodo.25131730) studies the extra constraints from exterior points. In particular, if exactly three points have no partner at a sum and its fiber has f ≥ 5 points, the largest B₂[2] subset of the entire cap-two parent has size floor(f/2)+5. The proof of existence is written and uses a finite calculation in the general case.
