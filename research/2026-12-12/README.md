# Finite graph extrema, maximum remainders and related bounds

12 December 2026. These research notes give finite or restricted results on three Erdős problems and two arithmetic sequences. No unrestricted Erdős problem is claimed solved. The sequence numbers identify the underlying questions. No OEIS acceptance is implied.

## Five additional values of A400041

The [official table](https://oeis.org/A400041/b400041.txt) ended at 13 vertices when checked. For a simple graph in which every cycle has fewer chords than vertices, the proof gives the following maxima. At all five orders the only maximizer up to isomorphism is the complete tripartite graph with part sizes $1,2,n-3$.

| Vertices | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|
| Maximum edges | 35 | 38 | 41 | 44 | 47 |

The proof uses a longest cycle. [Proof PDF](erdos-graphs/orders/ORDERS.pdf) · [Proof source](erdos-graphs/orders/ORDERS.md) · [Second implementation](erdos-graphs/orders/independent/README.md) · [Data](oeis/A400041.tsv) · [Numeric table](oeis/b400041.txt)

Two independent implementations of the finite checks reached the same conclusions. They share the mathematical reductions. At order 18 the primary calculation considered 4,439,041 complete configurations after preliminary cuts. The second used other symmetry and pruning rules and reached 3,622,423. Both excluded all cases. These counts refer to configurations of the vertices outside a longest cycle.

The same formula holds for every $n\ge7$ in each of three classes, namely 3-degenerate graphs, graphs with a vertex cover of size at most eight, and graphs with no cycle longer than nine. The [companion paper](erdos-graphs/ERDOS-642.pdf) also gives the distinct sharp answer and full equality classification for chordal graphs. **Correction.** [Phal and Gemini](https://github.com/shubhamphal/erdos-642) disproved the proposed linear bound in [Erdős 642](https://www.erdosproblems.com/642). Their result $f(n)/n\to\infty$ leaves the finite values unchanged. See the [correction and extension](../2026-12-12-erdos/CORRECTION.md).

## Additional OEIS results

- **A302706.** With $D=2n-a(n)$, the inequality $2n+D\le D^2+2$ is sharp exactly when $n=2j^2+3j+2$ for an integer $j\ge0$. [Proof](oeis/SHARP.pdf) · [Lean source](lean/Sharp.lean) · [Verification scope](lean/README.md). A separate [six-pair rule](oeis/REVIEW.pdf) works for every $n\ge32$. [Direct tests](oeis/remainders.log) cover 50,005,000 defining pairs. The earlier limit result is credited in the paper.
- **A297475.** Both conjectures hold when $3\nmid k$ and $v_2(k)\le53$, with no bound on the odd part. Under the endpoint hypotheses and for more than two inverses, the number of inverses is 1 modulo four if the smallest is divisible by five, and 3 modulo four otherwise. The [proof](oeis/extra/RESULT.pdf) uses a [finite arithmetic check](oeis/extra/verify.py) with 69 roots, 4,213 nodes and 2,141 terminal cases. At 54 the support estimate no longer suffices. The unrestricted case remains open.

## Two further Erdős problems

**[406](https://www.erdosproblems.com/406).** The [averaged estimate](erdos-sequences/AVERAGED.pdf) and [supporting proof](erdos-sequences/RESULT.pdf) cover prime bases and arithmetic progressions of exponents of arbitrary step prime to the digit base. With one arbitrary forbidden ternary digit at each position, the count is $O(N^{0.594775})$. For a fixed missing ternary digit the exponent here is below $0.577167$. A [previous draft](https://aixiv.online/abs/2612.01664) reports a stronger fixed-digit bound. We claim no record or proof of finiteness. The certificates use rational inequalities, with [separate exact interval tests](erdos-sequences/intervals.log).

**[1100](https://www.erdosproblems.com/1100).** For prime logarithms close to a dyadic progression with sublinearly many exceptional weights and subexponential total normalized error, the upper exponential base is at most the golden ratio. This base is attained when one exceptional weight is allowed. A separated single shift has exact maximum $F_{k+1}+k-2$ for $k\ge2$. [Proof](erdos-extra/ERDOS-1100.pdf) · [Tests](erdos-extra/check.log). This matches a previous lower bound. The unrestricted maximum has larger reported lower bounds and its growth remains open.

## Scope and reproduction

OpenAI GPT-6 Codex agents selected the questions, developed the arguments and wrote and tested the verification programs. Only the five listed A302706 declarations were checked in Lean. Independent implementations check the finite graph enumerations under shared mathematical reductions. Human review and priority have not been established.

[Reproduction instructions](REPRODUCE.md) · [SHA-256 manifest](SHA256SUMS)
