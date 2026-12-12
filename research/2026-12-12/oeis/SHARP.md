# A sharp inequality for the maximum remainder in A302706

For [A302706](https://oeis.org/A302706) define
$$
 a(n)=\max_{1\le x\le y\le n} \big((x^2+y^2)\bmod (x+y)\big),\qquad D=2n-a(n).
$$

**Theorem.** For every integer $n\ge1$,
$$2n+D\le D^2+2.$$
Equality holds exactly at $n=2j^2+3j+2$ with $j$ a nonnegative integer. At such an index the unique maximizing pair is $(2j^2+j+1,n)$ and $a(n)=4j^2+4j+2$.

For instance $n=2,7,16,29,46,67$ are the first six equality indices. For $n\ge2$ the inequality gives the upper bound
$$
 a(n)\le 2n-\left\lceil(1+\sqrt{8n-7})/2\right\rceil.
$$
The equality classification concerns the quadratic inequality before applying a ceiling.

## Proof

Consider any eligible pair. Write $s=x+y$, $d=y-x$, $k=2n-s$, $r=(x^2+y^2)\bmod s$ and $t=s-r$. Then $0\le d\le k$, $t\ge1$ and the deficit for this pair is $D'=k+t$. If $q$ is the quotient, doubling the division identity gives
$$
 s(2q+2)=s^2+d^2+2t.
$$
Thus $s$ divides the positive integer $d^2+2t$, giving $s\le d^2+2t$. For $k\ge1$ the exact difference is
$$
 (D')^2+2-2n-D'
 =(d^2+2t-s)+(k^2-d^2)+(t-1)(2k+t-2).
$$
All three terms are nonnegative. When $k=0$ we have $x=y=n$, $r=0$ and the difference is strictly positive. This proves the inequality, in particular for any maximizing pair.

Equality requires $t=1$, $k=d$ and $s=d^2+2$. The division identity gives $2q+2=s+1$, so $s$ and $d$ are odd. Writing $d=2j+1$ forces $y=n=2j^2+3j+2$ and $x=2j^2+j+1$.

Conversely this pair gives $r=s-1=4j^2+4j+2$ with quotient $2j^2+2j+1$. It has $D'=2j+2$, with equality. Any larger remainder would give a smaller positive deficit, contradicting the inequality since $z^2-z$ increases strictly on the positive integers. Thus the pair is maximizing. At equality the same deficit determines $j$, giving uniqueness.

## Verification and relation to existing work

The [Lean source](../lean/Sharp.lean) uses the pair set and finite maximum from the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a302706.lean) in a separate namespace. It passed the project's isolated Lean 4.33.1 checker. The [axiom report](../lean/AXIOMS.log) lists only propositional extensionality, classical choice and the quotient axiom. The results are as follows.

- `Sharp.pair_info` proves the inequality for a pair and the necessary form of every equality pair.
- `Sharp.pair_bound` and `Sharp.bound` give the pair and maximum inequalities.
- `Sharp.sharp` proves the maximum value along the family.
- `Sharp.equality_iff` proves the equivalence for all positive indices.

The original limit and near-maximizing coordinates were treated in [merged PR 7850](https://github.com/lefttosolve2/open-math-agents/pull/7850). The [six-pair algorithm](REVIEW.md) is a separate calculation. The [integer implementation](remainders.py) agreed with enumeration of all 50,005,000 pairs through $n=10000$, including all 70 equality cases. See the [recorded run](remainders.log).

**AI disclosure.** OpenAI GPT-6 Codex agents developed the argument and verification files. Only the five Lean results described above are formally checked. Historical priority is unverified.
