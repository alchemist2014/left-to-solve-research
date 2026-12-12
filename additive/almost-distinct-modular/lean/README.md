# From congruences to deterministic carry survivors

Let $n=L+H$, and let the signed weight at bit $i$ be $2^i u_i$ with $u_i$ any odd integer. Write $U_x$ for its ordinary weighted subset sum and $E_x$ for any integer edit depending only on the $H$ upper bits. Fix any integer shift $t$ and write $N=2^n+t$.

Starting from the actual congruence $U_x+E_x\equiv U_y+E_y\pmod N$, Lean obtains an integer wrap $z$ with $U_y+E_y-U_x-E_x=zN$. The trajectory starts at $a=zt+E_x-E_y$. An explicit formula gives its carry at index $i$ by subtracting the ordinary suffix sums (measured in units of $2^i$) and subtracting $z2^{n-i}$. Splitting the sums at one bit proves the digit recurrence before any parity assumptions are used.

Oddness forces $y_i=x_i$ for even carry and $y_i=1-x_i$ for odd carry. The next carry is $c/2$ if even. If odd it is $(c+u_i)/2$ for a one-bit and $(c-u_i)/2$ for a zero-bit. This matches the deterministic recurrence in the certificate. Zero is absorbing. If the trajectory clears by $L$, the earlier encoding theorem implies $z=a=0$ and all $n$ bits agree.

For $N\ne0$ the packet also counts complete finite Boolean words. For each pair, integer division of the edited-sum difference by $N$ computes its candidate wrap. On a genuine collision the candidate is exact. Let $C$ be any finite set covering those initial carries and $S_a$ the set of words still carrying a nonzero value after $L$ bits from $a$. Then the number of words sharing their residue with any other word is at most $\sum_{a\in C}|S_a|$. The unconditional version takes $C$ to be the image of all ordered word pairs under this explicit calculation. The narrower interval used by the numerical certificate requires its separate size estimate.

The ten theorems certify the deterministic reduction and finite union bound. The formalization does not include the probabilistic lifetime analysis, interval-size estimates for particular coefficients, Fourier converse, or execution of the 2,048-bit certificate.

OpenAI Codex formalized these statements under the contributor’s direction. Run `lake env lean CarryTrajectory.lean` in the Lean 4.33.1 and Mathlib environment pinned in the [axiom report](CarryTrajectory.receipt.json). This standalone source incorporates the five encoding lemmas. [Fifteen formal statements](CarryTrajectory.lean) · [Frozen headers](CarryTrajectory.headers)

A second file proves an explicit optimizing system at shift three. It establishes the lower bound for every signed binary dilation and derives the unrestricted optimum from an explicit classification hypothesis supplied by the theorem of Cambie, Gao, Kim and Liu. [Shift-three proof and scope](shift-three/README.md)
