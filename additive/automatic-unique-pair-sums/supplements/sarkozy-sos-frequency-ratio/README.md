# The singleton-to-double ratio in Erdős’s 1980 construction

Sárközy and V. T. Sós asked in their 1997 Problem 4.2 whether the ratio of singly to doubly represented targets always has limit superior at least two for an infinite set of positive integers with at most two representations per target. For the opposite-parity powers construction that Erdős published in 1980, the ratio tends to zero. Consequently the sharp universal lower bound in the printed question is zero. This historical companion works out the exact counts in Erdős’s set. [Sárközy and T. Sós, printed pp. 134, 137](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=9) · [Erdős, proof of Theorem 1′, printed p. 44](https://users.renyi.hu/~p_erdos/1980-39.pdf#page=2)

Let $r_A(t)$ count pairs $(a,a')$ with $a,a'\in A$, $a\le a'$ and $a+a'=t$. Write $N_k(X)$ for the number of target integers $t\le X$ with $r_A(t)=k$. This is the unordered convention of equation (4.3) in the 1997 chapter. Diagonal pairs count once.

## Counting the targets

In his proof concerning repeated sums under finite partitions, Erdős allows $n_i=4^i$ and takes all $n_i+n_j$ with indices of opposite parity. Indexing powers from zero gives

$$
 A=\{4^{2i}+4^{2j+1}:i,j\ge0\}.
$$

Every pair sum has two even-position tokens and two odd-position tokens. A position contains at most two tokens, so no base-four carries occur. The digits recover both multisets. When both multisets consist of two distinct positions, their two possible matchings give two different unordered pairs of marks. If either multiset repeats a position, there is exactly one matching up to exchanging the marks. This proves the representation cap at every integer.

At $X=4^d-1$, let $e=\lceil d/2\rceil$ and $o=\lfloor d/2\rfloor$. Every valid pair sum supported on the first $d$ positions lies below $4^d$, since each digit is at most two. Every sum using a higher position is at least $4^d$. The three singleton cases repeat both positions, only the even position, or only the odd position, respectively. Hence

$$
 N_1(4^d-1)=eo+e\binom{o}{2}+o\binom e2=\frac{eod}{2},
 \qquad N_2(4^d-1)=\binom e2\binom o2.
$$

Both counts are monotone. Squeezing between consecutive powers of four gives, for arbitrary $X\to\infty$,

$$
 N_1(X)\sim\frac{(\log_4 X)^3}{8},\qquad
 N_2(X)\sim\frac{(\log_4 X)^4}{64},\qquad
 \frac{N_1(X)}{N_2(X)}\sim\frac{8}{\log_4 X}.
$$

The denominator is eventually positive. The zero limit attains the lower bound because target counts are nonnegative whenever their quotient is defined. The singleton count itself grows without bound. The question whether every infinite set with cap two has infinitely many singleton sums remains open. The ratio calculation concerns the 1997 frequency question.

## Verification and attribution

Running `python3 check.py` enumerates all unordered numerical pair sums at each of the 24 cutoffs $4^d-1$, for $1\le d\le24$. At $d=24$ the 144 marks give 1,728 singly and 4,356 doubly represented targets. A separate verification decoded every integer from 0 through 262,143 directly from its base-four digits and compared the predicted representation count with the sorted-pair count, including targets of multiplicity zero. [Checker](check.py) · [Exact counts](results.json)

Erdős supplied the set. Sárközy and T. Sós posed the printed question. Under the research director’s direction, OpenAI Codex prepared and checked this calculation connecting their work. This companion makes no claim of priority for the construction or for the frequency observation.

Lean 4.33.1 now verifies the exact counts below every power of 4 and the real limit over every integer cutoff, including the leading constant 8 after scaling by the base-four logarithm. The complete source includes the definitions of the set and its unordered representations. [Standalone proof](lean/complete/FrequencyTheorem.lean) · [Axiom report](lean/complete/Receipt.json)
