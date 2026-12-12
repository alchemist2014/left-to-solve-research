# Uniform digit counts along powers in arithmetic progressions

This strengthens the interval bound in the [digit-tree proof](RESULT.md). It also gives an asymptotic with a relative error for each allowed pattern, uniformly as the number of digit constraints grows.

## The counting statement

Fix an odd prime $p$, integers $g\ge2$ prime to $p$ and $2\le d<p$. Prescribe any $d$ allowed base-$p$ digits at each position, independently of the other positions. Count exponents $n=n_0+hm$ with $0\le m<N$, $n_0\ge0$, $h\ge1$ and $p\nmid h$. An optional positive integer multiplier $a$ prime to $p$ may be used in the target $a g^n$. Constants below are independent of $a,n_0,h$ and the digit prescriptions.

Let $s=v_p(g^{p-1}-1)$. Test the bottom $s+K$ digits with leading zeros supplied and put $P=p^K$, $\alpha=\log_p d$. Let $B$ be the number of classes $m\bmod(p-1)$ for which the fixed bottom $s$ digits pass. For $N\le P\le N^{2-\varepsilon}$ we obtain
$$
 C_K=\frac{BN}{p-1}P^{\alpha-1}
 +O_{p,g,\varepsilon}\!\left(P^{\alpha-\beta}(P/N)^{-\delta}\right).
 \tag{A}
$$
The following constants work, where $\beta=-\tfrac12\log_p\kappa$, $\delta=\log_p(\kappa/\lambda)$,
$b_*=\beta/(1-\delta)$ and $\theta=(\alpha-b_*)/(1-b_*)$.

| Allowed digits | $\kappa$ | $\lambda$ | $\theta$ (truncated) |
|---|---|---|---|
| Ternary pairs, same gap at every position | $0.79703$ | $0.64832$ | $0.577166248\ldots$ |
| Base-five pairs, same gap at every position | $0.91887$ | $0.64102$ | $0.410722592\ldots$ |
| Arbitrary ternary pairs | $\sqrt{37/50}$ | $2/3$ | $0.594774906\ldots$ |

Each fixed-gap row permits separate translations of the digit pair at every position, keeping both digits inside the digit range without wraparound. In the last row even the gap can vary. At $P\asymp N^{1/(1-b_*)}$ the whole-power count is $O(N^\theta)$, since failure due to zero padding can affect only $O_{p,g}(1+\log N)$ powers. For $B>0$ and $N\le P\le N^{1/(1-b_*)-\eta}$ the relative error in (A) is $O(N^{-\eta(1-\beta-\delta)})$. If $B=0$ the padded count is zero. For example, along any such progression with $g=2$ the arbitrary ternary pair estimate gives relative error $O(N^{-0.005})$ at $K=\lfloor1.09\log_3 N\rfloor$ whenever $B>0$.

For [Erdős 406](https://www.erdosproblems.com/406) this bounds the exceptional count on intervals. Finiteness remains open. [Yu, Theorem 1.3](https://arxiv.org/html/2611.35742v1#S1) gives exponent $0.6050761\ldots$ for the original problem. There is substantial overlap with earlier work. [Thaler](https://aixiv.online/abs/2611.01216) considers multipliers. [Ullberg and collaborators](https://aixiv.online/html/2612.01664v1) already use the binary tree and averaging of low frequency digits and propose the stronger exponent $0.547722972$ for ordinary powers missing a fixed digit. [A separate draft](https://aixiv.online/abs/2612.01792) gives uniform suffix results for omission of 2. We have not independently verified those entire papers. The emphasis here is the short argument for variable digit masks, other prime bases and arbitrary steps prime to $p$. Historical priority is unverified.

## Averaging over a frequency interval

Use the maps and notation of equations (1) through (4) in the digit-tree proof. Splitting $m=c+(p-1)r$ now replaces its initial unit by $a g^{n_0+hc}$ and its base by $g^{(p-1)h}$. The valuation $s$ stays fixed because $p\nmid h$. The proofs of bijectivity and affine lifting use only the unit conditions and $s$, so all constants are uniform. Classes failing the bottom test can be discarded.

In addition to the operator $H_D$ selecting the $d$ largest children, define the average over all $p$ children
$$
 G_D V(x)=\frac1p\sum_{i=0}^{p-1} f_D((x+i)/p)V((x+i)/p).
$$
Suppose products of length $j$ applied to $1$ for the two operators are bounded respectively by $O(\kappa^j)$ and $O(\lambda^j)$, uniformly for contiguous blocks in the relevant order. Assume $0<\lambda<\kappa<1$, $0< b_*<\min(\alpha,1/2)$ and $0<\delta<1$. In particular $1-\beta-\delta>0$.

These hypotheses also give a qualitative result for general $p,d$. Indeed the compactness argument of the digit-tree proof gives $H_D1\le\rho<1$ uniformly, hence $G_D1\le\rho$ as well. We may take $\rho\ge1/d>1/p$ by considering a selection that includes the zero child at $x=0$. Set $\lambda=\rho$ and take $\kappa\in(\rho,1)$ sufficiently close to one. Then $\delta<1$ and $b_*$ can be made arbitrarily small and positive.

For $Q=p^v$, $l=\lfloor v/2\rfloor$, and any interval $U$ of $M\ge1$ integers, the normalized sums satisfy
$$
 \sum_{t\in U,\ p\nmid t}|F_v(t)|
 \ll M Q^{-\beta}\min(M,\sqrt Q)^{-\delta}.
 \tag{B}
$$
To see this, take $J=\min(l,\lfloor\log_p M\rfloor)$. In (3), for a fixed unit $t$, reveal the first $J$ digits of the slope $w=t[z(u+p^s A)]^{-1}$. Here $A$ denotes the random allowed lower block, $u$ the fixed bottom residue and $z$ the affine lift unit. In the fixed-gap case multiply this slope by the gap and use $f(x)=|\cos(\pi x)|$ throughout. This permutes residues bijectively. When $J\ge s$ the revealed slope fixes precisely the first $J-s$ digits of $A$. When $J<s$ it fixes none. Conditional on the revealed digits, the remaining product has mean $O(\kappa^{l-J})$ by (1), absorbing at most $s$ deterministic steps into the constant.

Now sum the retained prefix over $t$ first for each $A$. Each slope residue modulo $p^J$ occurs at most $M/p^J+1\le2M/p^J$ times, since the slope is a unit multiple of $t$. All terms are nonnegative, so the full residue sum is an upper bound after including the missing residues. Its normalized value is the product of $J$ full operators applied to $1$ at $x=0$. Consequently the left side of (B) is $O(M\kappa^{l-J}\lambda^J)$. Since $p^J\asymp_p\min(M,\sqrt Q)$ this proves (B).

## Fourier inversion without smoothing

For each surviving class the $r$ interval has length $L=N/(p-1)+O(1)\le N$. Its Fourier magnitude at $t/Q$, $0<|t|\le Q/2$, is $O(\min(N,Q/|t|))$. If $Q>N$ sum first to $M_0=Q/N$ and then in dyadic shells starting at $M_0$. By (B) the initial contribution, including the factor $|F_v(t)|$, is $O(Q^{1-\beta}M_0^{-\delta})$. At each scale $M\ge M_0$ the corresponding bound is $O(Q^{1-\beta}\min(M,\sqrt Q)^{-\delta})$. The scales to $\sqrt Q$ sum geometrically. Above $\sqrt Q$ there are $O(1+\log Q)$ scales and
$$
 (M_0/\sqrt Q)^\delta(1+\log Q)\ll_{\varepsilon,\delta}1
$$
by $Q\le N^{2-\varepsilon}$. If $Q\le N$, use the shell argument starting at 1 to get $O(Q^{1-\beta})$.

The frequency of conductor one gives exactly $L P^{\alpha-1}$ per class by bijectivity. For all other frequencies use compatibility under reduction as in (4). Multiplying the conductor sums by $P^{\alpha-1}$ and summing geometrically gives the error in (A), since $1-\beta-\delta>0$. This also absorbs rounding of $L$. Dividing the error by $NP^{\alpha-1}$ gives $P^{1-\beta-\delta}N^{\delta-1}$, proving the asserted range and optimization.

## Verification of constants

For the mixed row, (1) follows from [check.py](check.py). The three values of $|\cos(\pi(x+j)/3)|$ have sum at most 2. Indeed the sum is a real projection of a signed sum of the three unit vectors with angles $0,\pi/3,2\pi/3$ after common rotation, and each signed sum has length at most two. Doubling the argument permutes the residues and changes the common rotation, so $G_D1\le2/3$ also holds at gap two.

The [rational checker](averaged.py) verifies the fixed-gap rows for both operators. For each pair $(p,r)$ with $r=2$ or $r=p$, propose a symmetric, piecewise linear positive function $W$ on the mesh $i/512$. Floating point is used only to propose rational values. At every node the checker bounds the mean of the $r$ largest values $|\cos(\pi y)|W(y)$ at children $y=(x+j)/p$, minus the proposed rate times $W(x)$. A degree-16 alternating Taylor upper bound at $3.1415926535\min(y,1-y)$ suffices. The bracket on $\pi$ follows from the alternating series in Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$.

On an open mesh cell no child crosses a knot of $W$ or a cosine cusp, since all their inverse images lie on the mesh. For each *fixed* subset of children the residual has second derivative bounded in absolute value by
$$
 R=\big((22/7)^2\max W+2(22/7)\operatorname{Lip}(W)\big)/p^2.
$$
Interpolation therefore costs at most $R/(8\cdot512^2)$, also after taking the maximum over subsets. The resulting four upper bounds are strictly negative. Positivity and homogeneity give the two iterative estimates. The exponent intervals in the [log](averaged.log) use rational remainders for the series of $2\operatorname{arctanh}((x-1)/(x+1))=\log x$.

The [interval checker](check_intervals.py) additionally tests the modular identities and the conductor decomposition against direct counts in 1,558 class-and-pattern cases. These include every ternary mask at depth five for the selected examples. See its [run log](intervals.log).

## Valuations

The binomial consequence of the digit-tree proof now gives $O_r(N^{0.577167}(1+\log N)^r)$ for at most $r$ carries in doubling $2^n$ in base 3. It holds uniformly along the progressions above. For at most $\lfloor(\log N)/1000\rfloor$ carries the exponent can be taken as $0.586$. Indeed $s+K\le1.05\log N$ eventually at the optimized depth. The cost of the union over exceptional positions is at most $N^{\log(1050e)/1000}$ by the same binomial estimate. The fixed-gap condition is preserved because the exceptional pair is $\{1,2\}$.

**AI disclosure.** OpenAI GPT-6 Codex agents developed and checked these arguments and prepared the code and text. The checks certify the finite inequalities. The analytic deductions have not been formalized in Lean.
