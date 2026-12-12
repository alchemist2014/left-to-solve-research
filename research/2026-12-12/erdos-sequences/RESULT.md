# Counting powers with restricted digits in short intervals

The [companion estimate](AVERAGED.md) strengthens these exponents by averaging and gives the comparison with [an earlier, stronger claim for fixed missing digits](https://aixiv.online/abs/2612.01664).

Let $T$ consist of the nonnegative integers $n$ for which all ternary digits of $2^n$ belong to $\{0,1\}$. For every interval $I$ of $N\ge 2$ consecutive nonnegative integers,
$$
 \#(T\cap I)\ll N^{\theta_3},\qquad
 \theta_3=\frac{\log_3 2-\tfrac12\log_3(5/4)}
                  {1-\tfrac12\log_3(5/4)}
          =0.5892112808\ldots.
$$
The implied constant is absolute. The finiteness of $T$ remains open. Han Yu's November 2026 preprint proves the same type of bound with exponent $0.6050761097\ldots$. Yu also reports stronger estimates with unspecified exponents and proofs outside the preprint. The comparison here is to Theorem 1.3 in version 1. Historical priority for this bound is unverified. [Erdős problem #406](https://www.erdosproblems.com/406) · [Yu, Theorem 1.3 and remarks](https://arxiv.org/html/2611.35742v1#S1) · [author's research page](https://math-hanyu.github.io/research.html)

The proof also gives the following conclusions.

- Every interval of length $N$ contains $O(N^{0.415537})$ exponents $n$ for which the base-five digits of $2^n$ all belong to $\{0,1\}$. The elementary exponent is $\log_5 2=0.4306765580\ldots$.
- Prescribe one forbidden ternary digit separately at each position, counting positions from the units digit. The number of $n$ in any interval of length $N$ for which $2^n$ avoids every prescribed digit at its designated position is $O(N^{0.603782})$, uniformly over the prescriptions. When the prescribed digits all belong to $\{0,2\}$, the exponent improves to $\theta_3$.
- For every fixed $r\ge0$, the number of $n$ in such an interval for which $v_3\binom{2^{n+1}}{2^n}\le r$ is $O_r(N^{\theta_3}(1+\log N)^r)$.

## A digit-tree estimate

Fix an odd prime $p$, an integer $g\ge2$ coprime to $p$, and digit alphabets $D_i\subseteq\{0,\ldots,p-1\}$ of the same size $2\le d<p$. Write $i=0$ for the units position. Set $\alpha=\log_p d$. We will show that some $\theta(p,d)<\alpha$ works uniformly for all choices of the $D_i$, with the implicit counting constant allowed to depend on $g,p,d$.

For a digit alphabet $D$, set $f_D(x)=d^{-1}|\sum_{a\in D}\exp(2\pi i a x)|$, and define a positive, positively homogeneous operator by
$$
 H_D W(x)=\max_{\substack{J\subseteq\{0,\ldots,p-1\}\\ |J|=d}}
     \frac1d\sum_{j\in J} f_D((x+j)/p)W((x+j)/p).
$$
Suppose that any relevant ordered product of $h$ of these operators takes a fixed positive, bounded weight $W$, bounded away from zero, to a function at most $\kappa^h W$, with $0<\kappa<1$. The order here is from the largest digit index in the upper block to the smallest. Iterating by monotonicity, and using $H_D1\le1$ for the final incomplete block, gives
$$
 H_{D_1'}\cdots H_{D_m'}1\ll_W \kappa^{m}
 \tag{1}
$$
for any allowable sequence. The constant can also depend on $h,\kappa$.

Every collection of size-$d$ alphabets admits such a bound with $h=1,W=1$. For two distinct child indices $j,j'$, equality $f_D((x+j)/p)=f_D((x+j')/p)=1$ would force $(a-b)(j-j')/p$ to be integral for distinct $a,b\in D$. Both factors are nonzero modulo $p$. Hence the average of any $d$ chosen children is strictly less than one, uniformly by compactness and the finiteness of the collection.

## Exponential sums from the exponent map

Set $b=g^{p-1}$ and $s=v_p(b-1)\ge1$. For each $c=0,\ldots,p-2$, the exponent class $n=c+(p-1)m$ yields $g^c b^m$. Write $u$ for the least nonnegative residue of $g^c$ modulo $p^s$. Its bottom $s$ digits are fixed. We can drop conditions on these digits for an upper bound. Write $P=p^K$. The map
$$
 m\bmod P\ \longmapsto\ (g^c b^m-u)/p^s\bmod P
$$
is a bijection. Indeed $v_p(b^{p^j}-1)=s+j$ by iterating the binomial theorem for odd $p$, and any further exponent factor coprime to $p$ leaves this valuation unchanged. Thus the order modulo $p^{s+K}$ is $p^K$. Let $\ell_K$ be the inverse map. The inverses are compatible under reduction of the modulus.

Let $S_K$ be the image under $\ell_K$ of the $d^K$ digit blocks in positions $s,\ldots,s+K-1$ allowed by the prescriptions. Let $F_K(t)$ denote the average of $\exp(2\pi i t m/P)$ over $m\in S_K$. For $p\nmid t$, we claim
$$
 |F_K(t)|\ll_{p,g,W,h,\kappa}\kappa^{K/2}.
 \tag{2}
$$

Split each such digit block as $A+p^k B$, where $k=\lceil K/2\rceil$ and $l=K-k$. Write $z=(b^{p^k}-1)/p^{s+k}$, a $p$-adic unit. The exact linearization is
$$
 \ell_K(A+p^kB)\equiv
 \ell_K(A)+p^kB\,[z(u+p^sA)]^{-1}\pmod{p^K}.
$$
The inverse in brackets is taken modulo $p^l$. To verify the formula, multiply $g^c b^{\ell_K(A)}$ by
$b^{p^k v}\equiv1+p^{s+k}zv\bmod p^{s+K}$. The second-degree terms vanish since $2(s+k)\ge s+K$.

Averaging first over $B$ and taking absolute values leaves
$$
 |F_K(t)|\le \mathbb E_A
 \prod_{j=1}^l f_{D_{s+k+l-j}}\!\left(\frac{w(A)\bmod p^j}{p^j}\right),
 \qquad w(A)=t[z(u+p^sA)]^{-1}\bmod p^l .
 \tag{3}
$$
If $l=0$, the empty product equals one. The first $\min(s,l)$ frequency digits are fixed. At any subsequent step, $w(A)\bmod p^j$, $j\ge s$, determines $A\bmod p^{j-s}$ bijectively on the allowed prefixes. The next digit $a$ in $A$ changes $w(A)\bmod p^{j+1}$ by a nonzero unit times $a p^j$ relative to the lift with $a=0$. This follows by subtracting the two reciprocals. The $d$ legal choices yield $d$ distinct, equally probable children. There are enough digits in $A$ because $l\le k$. The state $x=(w\bmod p^j)/p^j$ goes to $(x+j')/p$ for a child digit $j'$. Conditioning on this tree and using (1) bounds (3) by $O(\kappa^{\max(0,l-s)})$, proving (2). The equally probable branches retain information that disappears when enlarging the sum to all frequencies for a Parseval estimate.

For a nonzero frequency of conductor $Q=p^v$, $1\le v\le K$, compatibility of the inverse maps and the $d^{K-v}$ equal extensions show that $F_K(t)=F_v(t/p^{K-v})$. Thus
$$
 |F_K(t)|\ll Q^{-\beta},\qquad \beta=-\tfrac12\log_p\kappa.
 \tag{4}
$$
One may decrease $\beta$ so that $0<\beta<\alpha$.

## Counting on a translated interval

For an interval of $L\ge1$ consecutive $m$'s, use a translate of the convolution of the two integer intervals $[0,2L-1]$ and $[-2L+1,0]$, divided by $L$. Its triangular coefficients majorize the desired indicator after translation. Its zero-frequency value is $4L$. At a nonzero character $a/Q$, its Fourier magnitude is
$$
 \ll \min\!\left(L,\frac{Q^2}{L\min(a,Q-a)^2}\right).
$$
This follows from the geometric-sum formula. Summing over $1\le a<Q$ gives $O(Q)$. If $Q\ge L$, split at $Q/L$. If $Q<L$, use the convergent sum of reciprocal squares. Fourier inversion modulo $P$, grouping the characters by conductor using (4), now bounds the number of $m$ in the interval with $m\bmod P\in S_K$ by
$$
 \ll d^K\left(\frac LP+\frac1P\sum_{v=1}^K p^{(1-\beta)v}\right)
 \ll L P^{\alpha-1}+P^{\alpha-\beta}.
$$
Take $P\asymp N^{1/(1-\beta)}$, use $L\le N$, and sum over $p-1$ exponent classes. If an integer $g^n$ has fewer than $s+K$ digits, a prohibited padding zero could invalidate the digit-block test. All such $n$ satisfy $n=O_{p,g}(1+\log N)$, which is absorbed since $\beta<\alpha$. Hence a uniform exponent is
$$
 \theta=(\alpha-\beta)/(1-\beta)<\alpha.
 \tag{5}
$$

## Rational certificates for explicit exponents

When every alphabet consists of two digits at a fixed distance $a$, $1\le a<p$, one has $f_D(x)=|\cos(\pi a x)|$. Absorb the unit $a$ into $t$ in (3) and use $f(x)=|\cos(\pi x)|$ at every level. The following weights $W(x)=1-b(x-1/2)^2$, extended periodically, certify $H W\le \kappa W$ for the corresponding two-child operator.

| $p$ | $b$ | $\kappa$ | $\theta$ from (5) |
|---|---|---|---|
| 3 | $7/10$ | $4/5$ | $0.5892112808\ldots$ |
| 5 | $21/100$ | $23/25$ | $0.4155366466\ldots$ |

For general two-digit ternary alphabets the digit distances are $1,2$. Let $H_a$ use $f_a(y)=|\cos(\pi a y)|$. The certificate also verifies $H_aH_b1\le37/50$ for all four ordered choices $a,b\in\{1,2\}$. Equations (4) and (5) with $\kappa=\sqrt{37/50}$ give the exponent $0.6037810631\ldots$.

The companion file 'check.py' proves the function inequalities by finite rational arithmetic. By symmetry it suffices to use the grid $x=j/2000$, $0\le j\le1000$, and its nearest-point error $1/4000$. For every rational $y$ put $v=(333/106)\operatorname{dist}(y,\mathbb Z)$. Since $333/106<\pi<22/7$, monotonicity of cosine on $[0,\pi/2]$ and the alternating Taylor bound give
$$
 |\cos(\pi y)|\le \sum_{i=0}^4(-1)^i v^{2i}/(2i)!.
$$
The Lipschitz constant of $HW-\kappa W$ is at most $(22/7+b)/p+\kappa b$. A maximum over candidate subsets preserves their common Lipschitz bound. For $H_aH_b1$ the corresponding bound is $2(22/7)(1/3+1/9)$, by the product inequality for functions bounded by one. After adding the nearest-point errors the two residuals are below $-0.00086,-0.00068$, respectively, and the mixed upper bound is below $0.73932$. The certificate uses exact fractions for every inequality. The displayed decimals only explain their sizes.

## A binomial consequence

Each ternary digit 2 in $2^n$ causes a carry when adding $2^n$ to itself. By Kummer's carry theorem their number is at most $v_3\binom{2^{n+1}}{2^n}$. For at most $r$ such digits, choose up to $r$ exceptional positions among the bottom $s+K$ digits. At each chosen position permit $\{1,2\}$, and use $\{0,1\}$ elsewhere. These two alphabets have the same gap 1, so the fixed-gap proof counts each prescription with the same bound, using only the bottom $s+K$ digits. Their number is $O_r((1+\log N)^r)$. This proves the third consequence. The carry formula also follows directly by subtracting the base-three Legendre digit-sum formulas for the factorial valuations.

The argument also permits the valuation threshold to grow. Uniformly over the interval $I$,
$$
 \#\{n\in I:v_3\binom{2^{n+1}}{2^n}\le (\log N)/1000\}\ll N^{0.598},
$$
where $\log$ is the natural logarithm. Choose $K=\lceil\log_3(N)/(1-\beta)\rceil$ with $\beta=\tfrac12\log_3(5/4)$. Here $s=1$. For all sufficiently large $N$, $M=K+1\le1.02\log N$. For $1\le r=\lfloor(\log N)/1000\rfloor$, use
$\sum_{j=0}^r\binom{M}{j}\le(eM/r)^r$, obtained by multiplying the binomial expansion of $(1+r/M)^M$ by $(M/r)^r$. Since $t\log(eM/t)$ increases for $0<t<M$, the additional exponent is at most $\log(1020e)/1000<0.008$. Adding this to $\theta_3$ gives an exponent smaller than $0.598$.

Yu's local exponent coordinates, block linearization and interval smoothing are the starting points for this argument. The tree estimate in (3), the explicit weights and the varying-alphabet version provide the extra conclusions. [Yu, proof](https://arxiv.org/html/2611.35742v1#S3) · [Lagarias, earlier ternary expansion results](https://arxiv.org/abs/math/0512006)

**AI disclosure.** OpenAI GPT-6 Codex agents prepared this note and the accompanying mathematical checks. The written arguments in this file have not been formalized in Lean.
