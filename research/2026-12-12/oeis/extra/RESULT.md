# Totient targets prime to three through valuation 53

Let $S=\{x\ge1:\varphi(x)=k\}$, where $k$
is a positive integer. Assume $|S|>1$ and $u=\min S$ divides $\max S$.

**Theorem.** Suppose $3\nmid k$ and $v_2(k)\le53$. If $|S|>2$, then
$3\parallel u$, $25\nmid u$, and
$$
|S|\equiv
\begin{cases}
3\pmod4 &\text{if } 5\nmid u,\\
1\pmod4 &\text{if } 5\mid u.
\end{cases}
$$
In particular both [A297475 conjectures](https://oeis.org/A297475) hold
in this family, with arbitrary odd part prime to three. The exclusion of [A007366](https://oeis.org/A007366) in the second conjecture removes precisely targets with two inverses.

The proof uses a finite calculation over prime supports. The argument allows targets for which $5\mid k$. For comparison, [the existing Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/139654) treats targets not divisible by eight without the restriction $3\nmid k$. The unrestricted conjectures remain open.
[Standalone verifier](verify.py) and [recorded output](verify.log)

## 1. Cores and the least inverse

Only multiplication of an odd integer by two can preserve its totient
under multiplication by a factor exceeding one. Thus $u$ is odd and
$\max S=2u$. A different odd inverse would give a larger even inverse
on doubling, so $u$ is unique among odd inverses.

Strip off all powers of two and those primes from $3,5,17,257,65537$
that occur exactly once. The remaining odd number $t$ is the core.
Write $k=2^r\varphi(t)$. The stripped primes have weights
$1,2,4,8,16$, respectively. A weight is available if its prime does
not divide $t$. For every subset of available weights with sum
$w\le r$ and prime product $P$, there is an even inverse
$2^{r-w+1}Pt$. There is also an odd inverse $Pt$ if $w=r$.
These are all the possibilities by unique factorization. Since
$3\nmid k$, no inverse contains $9$ and weight 1 is always available.

In the core of $u$, the weight-$r$ subset forms an initial segment
of the available weights. Otherwise trading a chosen larger weight for
an omitted smaller one would increase the even inverse $2u$, as the
normalized factor of weight $i$ is $1+2^{-i}$. For a segment of
length $h$, the count is $2^h+1$, since the next weight exceeds
the sum of all preceding weights.

Write $R(n)=n/\varphi(n)$. We first show that if $h=0$ and another
core exists, then
$$
                         R(u)\ge\frac{65535}{32768}.                 \tag{1}
$$
Take any other core $t$. Its parameter satisfies $r\ge2$, since
the smaller budgets give an odd inverse. Every even inverse $x$ gives
$R(u)\ge x/(2k)$.

* If $5\mid t$, then $25\mid t$. If 11 is absent, replace one copy
  of 5 by 11, keeping a 5. This doubles the totient, leaving at least
  one unit of weight. If 11 is present, leave $t$ unchanged. Using
  weight 1 in either case gives $R(u)\ge(3/2)(5/4)(11/10)$.
* Otherwise weights 1 and 2 are available and $r\ge4$. Suppose
  $17\mid t$, necessarily at least twice. If $137\nmid t$, replace
  one 17 by 137, multiplying the totient by eight. At $r=4,5$,
  the residual weight 1 or 2 gives an odd inverse containing a singleton
  3 or 5, contradicting $h=0$. At $r\ge6$, include 3 and 5 in
  the even inverse. If 137 was present already, directly include 3
  and 5. This yields $R(u)\ge(15/8)(17/16)(137/136)$.
* In the remaining case $r\ge8$, since the three smaller weights
  fill every smaller budget. Include 3, 5 and 17 in the even inverse,
  and include 257 if available. Otherwise 257 already divides $t$.
  This gives $R(u)\ge(255/128)(257/256)$.

All three lower bounds imply (1).

But $h=0$ excludes 3 from $u$, so every prime $p\mid u$ is
congruent to 5 modulo 6 since $3\nmid k$. Its cost is
$c_p=v_2(p-1)$, with $\sum_{p\mid u}c_p\le53$. The first 53
cost-one primes in this progression end at 1307. A prime larger than
1307 can be replaced in the support bound by an unused one of those
53 primes, increasing the product while preserving the budget bound.
To maximize $\prod p/(p-1)$, initialize $M_0,\ldots,M_{53}$ to
one, and for each eligible prime through 1307 update in decreasing
order of $i\ge c_p$ by
$$
M_i\gets\max\{M_i,M_{i-c_p}\,p/(p-1)\}.
$$
The two options omit or include this prime, so this computes the
exact maximum for each budget. The verifier gives
$$
M_{53}=
\frac{6074831503211166002570887657089549144242375209}
{3043468834851493001784183553943142400000000000}
<65535/32768,
$$
contradicting (1). Thus $|S|>2$ implies $h\ge1$ and $3\parallel u$.

## 2. A replacement lemma

For $r\ge1$, let $D_r$ be the product of $25$ and the squares
of the primes of weights $4,8,16$ whose weights are at most $r$.
We claim there is **no** odd $t$ satisfying
$$
              3\nmid t,\qquad D_r\mid t,\qquad k=2^r\varphi(t).
                                                                  \tag{2}
$$
Here $t$ need not be a stripped core. In fact this lemma uses only
the endpoints and valuation bound, with no condition on $3\mid k$.
For $r\ge24$ the cost is at least $24+2+4+8+16=54$.
We prove the other stages in order $r=1,\ldots,23$.

The key comparison is $R(u)\ge(3/2)R(t)$, obtained from the even
inverse $2^r3t$. A node of the proof specifies $t=AEB$, with
the exact powers in $A$ known, $E$ any product of extra powers
of designated primes in $A$, and $B$ coprime to $A$. Begin with
the factors of $D_r$, allowing arbitrary extra copies of each prime
other than 5. Split the exponent of 5 into $2,3,\ge4$, designating
5 only in the third branch and then placing $5^4$ in $A$.

Look for a positive integer $C$ supported on the primes of $A$
and retaining every designated prime, together with a prime $p>5$
outside $A$ and a nonnegative integer $g$ such that
$$
                2^r\varphi(A)=2^g\varphi(Cp).                     \tag{3}
$$
In each of the following three cases, $p$ **must** divide $B$.
Otherwise $t'=CpEB$ satisfies $k=2^g\varphi(t')$ by (3), since
the extra copies in $E$ scale both totients by exactly $E$.

1. For $g=0$, the odd inverse $t'$ has
   $R(t')\le R(t)p/(p-1)<(3/2)R(t)$, impossible.
2. For $g=1$ and $5\nmid C$, the prime 5 is absent from $t'$
   because 5 was retained whenever designated. The odd inverse
   $3t'$ has $R(3t')\le(3/2)(4/5)R(t)p/(p-1)<(3/2)R(t)$.
3. For $1\le g<r$ and $D_g\mid C$, the number $t'$ violates
   the already proved stage $g$.

The verifier finds enough forced primes to exhaust the valuation
budget. Every distinct forced prime costs $c_p$, even before its
exponent is known. If $r$ plus the costs of the primes in $A$ and
all pending forced primes exceeds 53, the node is closed. Otherwise
move one pending prime into $A$, branching on exponent one or at
least two. In the latter branch use exponent two and designate the
prime. All other forced primes remain mandatory in both branches.

For reproducibility, the search tries dropping up to three singleton
primes, absorbing portions of their odd predecessor factors into
surviving primes, then reducing selected repeated exponents. Completeness
of that search is unnecessary. Each forced prime is checked by trial
division, the support and designated primes are checked, and (3) is
verified by direct integer multiplication. A branch without either
excess cost or a forced prime to split raises an error. Running
`python3 -B verify.py` checks 69 roots, 4,213 nodes and 2,141 closed
leaves. This proves (2).

## 3. The count modulo four

If $25\mid u$ and $3\parallel u$, then $t=u/3$ violates (2)
at $r=1$. Thus $|S|>2$ implies $25\nmid u$. In the core of
$u$, weight 2 is therefore available. Its initial segment has
length one if $5\nmid u$ and length at least two if $5\mid u$.
The contribution is respectively 3 or 1 modulo four.

Take any core $t$ with no odd inverse. If weight 2 is available,
put $d=2$. Otherwise $25\mid t$, and take $d$ to be the least
available weight among $4,8,16$. If none exists, (2) already rules
out this core. For any feasible subset of weights greater than $d$,
let $P$ be its prime product and $s$ the residual budget. Then
$s=0,1,d$ is impossible, since each such budget can be filled
exactly, giving an odd inverse. For $2\le s<d$ the core contains
$25$ and every prime of weight $4,8,16$ at most $s$ at least
twice. Thus $Pt$ violates (2) at stage $s$. It follows that
$s\ge d+1$, so all four subsets of weights $1,d$ are feasible.
Each core of this kind contributes a multiple of four. This completes
the proof.

**AI disclosure.** OpenAI GPT-6 Codex agents prepared this note and the accompanying mathematical checks. The written arguments in this file have not been formalized in Lean.
