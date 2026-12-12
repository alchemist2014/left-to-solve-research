# Quadratic phases and the zeros of high derivatives in Erdős problem 906

**An explicit construction, sharp growth bounds and spiral patterns of zeros**

## 1. The answer

The answer to [Erdős problem 906](https://www.erdosproblems.com/906) is **yes**, even when the function must be transcendental. One example is
$$
 f(z)=\sum_{k=0}^{\infty}
 \frac{\exp(\pi i\sqrt2\,k^2)}{\sqrt{k!}}\,z^k .
 \tag{1}
$$
Every open disk contains a zero of $f^{(n)}$ for **every sufficiently large** $n$. Consequently the union of the zero sets along every infinite increasing sequence of derivative orders is dense. Conversely, failure in a disk along infinitely many orders would contradict that density.

The proof of the full assertion ends in Section 2. Section 3 determines the possible upper growth envelopes. Sections 4 to 6 locate the zeros on a spiral. For (1), the number of zeros of $f^{(n)}$ in $|z|\le r$, counted with multiplicity, is $r\sqrt n+O_R(1)$ uniformly on $0\le r\le R$. In any fixed annulus away from zero they eventually are simple and have both covering and separation bounds on scale $n^{-1/4}$.

**Attribution.** Earlier solutions include the Gaussian proposals in the [discussion](https://www.erdosproblems.com/forum/thread/906), [Hou's bounded random series](https://arxiv.org/abs/2607.20816) and the [sparse Fock construction](https://github.com/FDmd233/lean4-math-showcase/tree/main/projects/erdos-906-sparse-fock). [Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00759v1) give a probabilistic order-one construction and a finite-type obstruction. Quadratic phases have a long history in the theory of entire functions, including [Eremenko and Ostrovskii](https://arxiv.org/abs/0710.2870) and the earlier work they cite. Left to Solve has merged submissions [7228](https://github.com/lefttosolve2/open-math-agents/pull/7228) and [166841](https://github.com/lefttosolve2/open-math-agents/pull/166841). Here we study those phases in a family of varying derivatives. No first-solution or priority claim is made.

**An apparent conflict.** Theorem 1 of the [1973 Bulletin announcement by Boas and Reddy](https://doi.org/10.1090/S0002-9904-1973-13093-9), as printed and discussed in [Hou, Section 4](https://arxiv.org/pdf/2607.20816), would exclude (1). By Cauchy-Schwarz, $|f(z)|\le\sqrt2\exp(|z|^2)$. The proof below works directly in each fixed disk. The threshold may depend on the disk. We need no uniformity over centers escaping to infinity, the distinction highlighted by Hou.

## 2. A direct proof for an entire family

Let $\alpha$ be irrational. Take positive real numbers $b_j$, $j\ge1$, with
$$
 b_1=1,\qquad b_j\longrightarrow\infty,\qquad
 1\le\frac{b_{j+1}}{b_j}\le\sqrt{\frac{j+1}{j}}.
 \tag{2}
$$
Write $c_k=\prod_{j=1}^k b_j$, with $c_0=1$, and set
$$
 f(z)=\sum_{k\ge0}e^{\pi i\alpha k^2}c_k\frac{z^k}{k!}.
$$
Here $b_j\le\sqrt j$, so the series is entire and all coefficients are nonzero. In particular $f$ is transcendental even over $\mathbb C[z]$. A polynomial relation would give a polynomial growth bound at infinity by applying the polynomial root bound outside the zeros of the leading coefficient. Cauchy's estimates would then make $f$ a polynomial. Equation (1) takes $b_j=\sqrt j$. For $n\ge1$ put $B=b_n$ and
$$
 g_n(z)=\frac{f^{(n)}(z)}{f^{(n)}(0)}
       =\sum_{k\ge0}e^{\pi i\alpha(k^2+2nk)}
            \frac{c_{n+k}}{c_n}\frac{z^k}{k!}.
$$
Our two ingredients are an upper bound throughout a disk and a matching lower bound somewhere on every fixed arc.

### Radial size

On $|z|=r$ the moduli $a_k$ of the summands have ratios
$$
 \frac{a_k}{a_{k-1}}=\frac{r b_{n+k}}k,\qquad
 B\le b_{n+k}\le B\sqrt{1+k/n}.
$$
For $0\le r\le R$ we have
$$
 \log |g_n(z)|\le Br+O_R(1). \tag{3}
$$
Indeed for $k\le K=\lceil4(R+1)B\rceil$ the excess factor over $(Br)^k/k!$ is at most $\exp(k(k+1)/(4n))=O_R(1)$ because $B^2\le n$. Beyond $K$ the ratios are at most $RB/k+RB/(2n)<1/2$ for all large $n$. This proves (3), also at zeros using $\log 0=-\infty$.

For fixed $r>0$ let $m$ be the last index where $a_k$ attains its maximum $A$. The ratios decrease strictly by (2), and $m\ge\lfloor Br\rfloor$ tends to infinity. The term at $\lfloor Br\rfloor$ gives
$$
 \log A\ge Br-O_r(\log(2+B))
$$
by Stirling's formula. Moreover $r b_{n+m}\le r b_{n+m+1}<m+1$. Hence for $0\le j\le\sqrt m$,
$$
 \frac{a_{m-j}}{A}\ge\prod_{s=0}^{j-1}\frac{m-s}{m+1}\gg1.
$$
The bound follows by taking logs and using $\log(1-x)\ge-2x$ for $0\le x\le1/2$, for large $m$. Thus $S=\sum_k a_k^2\gg\sqrt m\,A^2$.

### Angular distribution

The probability measure $|g_n(re^{it})|^2dt/(2\pi S)$ converges weakly to uniform measure on the circle. For every fixed positive frequency $h$, the modulus of its Fourier coefficient equals
$$
 \frac1S\left|\sum_{k\ge0}a_{k+h}a_k e^{2\pi i\alpha hk}\right|.
$$
The product sequence is unimodal because its consecutive ratios decrease. Its total variation including the initial jump is at most $2A^2$. The geometric partial sums have modulus at most $2/|1-e^{2\pi i\alpha h}|$. Summation by parts bounds the displayed coefficient by $O_{\alpha,h}(A^2/S)=o(1)$. Negative frequencies follow by conjugation. Uniform approximation by trigonometric polynomials proves the convergence.

Every fixed arc of positive length therefore contains a point $z_n$ where
$$
 B^{-1}\log |g_n(z_n)|\ge r-o(1). \tag{4}
$$
Indeed the mean square on that arc is asymptotic to $S$.

### Why every large derivative has a zero in the disk

Suppose infinitely many $g_n$ have no zero on some open disk. Pass to those indices and shrink the disk to a bounded disk $D$ whose closure avoids zero. The harmonic functions $u_n=B^{-1}\log|g_n|$ on $D$ are uniformly bounded above by (3). On a fixed closed arc of positive length inside $D$, (4) bounds them below at one point per index.

For completeness, subtract $u_n$ from a common strict upper bound. Harnack's inequality for these positive harmonic functions bounds them at the center using the points on that compact arc, and then on each compact subdisk. Interior derivative bounds for harmonic functions and a diagonal subsequence give local uniform convergence of $u_n$ to a harmonic function $u$.

Equation (3) gives $u(z)\le |z|$. On every fixed closed subarc of a circle centered at zero inside $D$, the maximum of $u$ is its radius, by (4) and uniform convergence on the arc. Shrinking arcs to any given point gives $u(z)=|z|$ throughout $D$. This is impossible because $\Delta |z|=1/|z|$ there. This proves the assertion for every sequence (2) and every irrational $\alpha$.

## 3. How slowly can the function grow?

Write $M_f(r)=\max_{|z|=r}|f(z)|$. The following upper-envelope criterion holds for positive functions $H$ on $[1,\infty)$, without a monotonicity hypothesis.

**Theorem.** A transcendental entire function with the property in Section 1 can satisfy $\log M_f(r)\le rH(r)$ eventually if and only if $H(r)\to\infty$.

**Sufficiency.** For any choice in (2), put $K=\lceil4r^2\rceil$. Terms through $K$ in the absolute series sum to at most $\exp(rb_K)$. Subsequent ratios are at most $1/2$, giving
$$
 \log M_f(r)\le rb_K+\log 2.
$$
Let $h(t)=\inf_{s\ge\max(1,t)}H(s)$ and $d_j=\max(1,h(\sqrt{j-1}/2)/2)$. Set $b_1=1$ and
$$
 b_{j+1}=\min\big\{d_{j+1}, b_j\sqrt{(j+1)/j}\big\}.
$$
The sequence is nondecreasing, stays below $d_j$ and tends to infinity. Otherwise the first option eventually exceeds any bound on the sequence, forcing growth proportional to $\sqrt j$. Since $\sqrt{K-1}/2\le r$, for large $r$ we obtain $b_K\le H(r)/2$. Section 2 applies.

**Necessity.** In fact every such transcendental function has $\log M_f(r)/r\to\infty$. Write $a_j=f^{(j)}(0)$. If $|a_j|^{1/j}$ stays bounded, choose $L>1$ larger than its limsup. For any $N$ there is $n\ge N$ maximizing $|a_n|L^{-n}$ on this tail, since the terms decay to zero and infinitely many are positive. On $|z|\le\delta=1/(4L)$,
$$
 |f^{(n)}(z)-a_n|\le |a_n|(e^{1/4}-1)<|a_n|.
$$
This produces arbitrarily high derivatives missing a fixed disk.

Otherwise suppose $\log M_f(r)\le Cr$ along arbitrarily large radii, with $C\ge1$. Choose a fixed $L>\exp(4C+4)$ and put $K=\lfloor r\rfloor$. Choose $n\le K$ maximizing $|a_n|L^{-n}$ on $[0,K]$. Its maximum goes to infinity and $n\to\infty$. For $K/2\le j\le K$, Cauchy's estimate gives
$$
 |a_j|L^{-j}\le e^{Cr}j!/(rL)^j\le e^{Cr}L^{-K/2}=o(1).
$$
Thus $n<K/2$. The part of $f^{(n)}-a_n$ through degree $K-n$ has the previous bound on the same disk. The remaining terms are bounded in modulus by the sum of
$$
 T_k=e^{Cr}\frac{(n+k)!}{k!\,r^{n+k}}\delta^k,\qquad k\ge K+1-n .
$$
The first is at most $e^{Cr}(1+1/r)^n(\delta/r)^{K/2}=o(1)$, and $T_{k+1}/T_k\le 2\delta/r$. This tail is $o(1)$, while $|a_n|\to\infty$. Again infinitely many derivatives miss the disk, a contradiction.

For example $H(r)=\log\log(e^e+r)$ gives an order-one example. The necessity argument also rules out any subsequence of radii with bounded exponential type ratio.

## 4. A local theta function

We now assume $\alpha$ is badly approximable, meaning $\|p\alpha\|_{\mathbb R/\mathbb Z}\ge c/|p|$ for every nonzero integer $p$ and some $c>0$. This holds for $\sqrt2$, by factoring the nonzero integer $2p^2-q^2$ for $q$ the nearest integer to $p\sqrt2$.

**Spacing theorem.** Fix $0<a<b<\infty$. For every sufficiently large $n$, each point of $a\le|z|\le b$ lies within $C/\sqrt B$ of a zero of $g_n$. All zeros in this annulus are simple, and distinct ones have distance at least $c'/\sqrt B$. Here $B=b_n$ and the positive constants may depend on the annulus and $\alpha$. In (1) this is $n^{-1/4}$.

We allow $m\to\infty$ with $m\le C B$ for any fixed $C>0$. In particular $m^2/n\le C^2$, even when $m/B$ tends to zero. Use the local coordinate
$$
 z=(m/B)e^{i\phi+w/\sqrt m}.
$$
Divide $g_n(z)$ by its nonzero term of index $m$ and multiply by $m^{-1/4}$. Denote the resulting analytic function of $w$ by $G(w)$. With $\psi=\phi+2\pi\alpha(n+m)$ we claim the approximation, uniform on compact $w$-sets and in $\phi$,
$$
 G(w)=T(w)+O(m^{-1/4}),\quad
 T(w)=m^{-1/4}\sum_{j\in\mathbb Z}
 \exp\left(-\frac{j^2}{2m}+\pi i\alpha j^2+i\psi j+\frac{jw}{\sqrt m}\right).
 \tag{5}
$$

To see this, let $A_j$ be the ratio of the magnitudes of terms $m+j$ and $m$ at $w=0$, setting $A_j=0$ for $j<-m$. Thus $A_0=1$ and for $j>-m$
$$
 A_j/A_{j-1}=\frac{m}{m+j}\frac{b_{n+m+j}}B .
$$
For $|j|\le m/2$ the second factor has log between $0$ and $O(m/n)=O(1/m)$. Summing $\log(1+s/m)=s/m+O(s^2/m^2)$ forward or backward gives
$$
 \log A_j=-\frac{j^2}{2m}+O\left(\frac{|j|}{m}+\frac{|j|^3}{m^2}\right).
$$
Also $A_j\le C_1e^{-c_1j^2/m}$ there. For $j>0$ use $\log(1+s/m)\ge s/(2m)$ and absorb the linear error. For $j<0$ use $\log(1-s/m)\le-s/m$ in the reversed ratios. Beyond either endpoint the outward ratios are bounded away from one by monotonicity and the ratios at the endpoints. This holds for large $m$.

The mean value theorem for the exponential bounds the central difference $|A_j-e^{-j^2/(2m)}|$ by the error in the logarithm times $C_2e^{-c_2j^2/m}$. Even after weighting by $e^{K|j|/\sqrt m}$ for fixed $K$, its sum over the central range is $O_K(1)$ by comparison with Gaussian moments. Both tails have exponentially small weighted sum. Restoring the common phases and normalization proves (5).

## 5. Uniform control of the model zeros

Set $u=1/\sqrt m-2\pi i\alpha\sqrt m$ and $v=2\pi i\sqrt m$. The lattice $\mathcal L=\mathbb Zu+\mathbb Zv$ has area $2\pi$. Shifting the index in (5) gives
$$
 T(w+v)=T(w),\qquad T(w+u)=e^{w/\sqrt m+u/(2\sqrt m)+i\psi}T(w).
$$
Thus $P(w)=|T(w)|^2 e^{-(\Re w)^2}$ is periodic for this lattice. The function is nonzero as a function by its Fourier series. There is precisely one zero, counted with multiplicity, per fundamental cell. Indeed on a translate of the $u,v$ parallelogram with zero-free boundary the integrals of $T'/T$ on the two sides parallel to $u$ cancel. The logarithmic derivatives on the sides parallel to $v$ differ by $1/\sqrt m$, giving total integral $2\pi i$. Pairing indices $j$ and $1-j$ places a zero at
$$
 w_*=(u+v)/2-i\psi\sqrt m.
$$
Consequently the zeros are exactly $w_*+\mathcal L$ and are simple.

The model, separately from the coefficients of $g_n$, also makes sense for real $m\ge 1$. Every nonzero lattice vector has length at least a constant $\sigma>0$ independent of $m$. For $p\ne0$,
$$
 |pu+qv|^2=p^2/m+4\pi^2m(q-p\alpha)^2\ge4\pi c,
$$
and a nonzero multiple of $v$ has length at least $2\pi$. There is also a fundamental parallelogram of uniformly bounded diameter $D$. A shortest vector has length bounded above by the area bound for the disk of half its length on the quotient torus. It is primitive, so it extends to an integer basis. Subtract multiples of it from the other vector to bound the parallel component by half the shortest length. The perpendicular component is at most $2\pi/\sigma$.

We record why the theta functions stay uniformly nondegenerate. For any fundamental cell $Q$,
$$
 \int_Q P\,dA=2\pi\sqrt\pi.
$$
Indeed one can integrate on the rectangle of width $1/\sqrt m$ and height $2\pi\sqrt m$, which tiles by the lattice up to boundaries. Integration first in the imaginary direction eliminates unequal frequencies and gives $2\pi\sum_j\exp(-(x-j/\sqrt m)^2)$ at real part $x$. Integrating the width gives the assertion.

Use cells of diameter at most $D$. A fixed disk meets only boundedly many such cells since they have disjoint interiors, area $2\pi$ and lie in the disk enlarged by $D$. Thus $T$ is uniformly bounded in local square mean, and hence locally uniformly bounded by the mean-value inequality. Every sequence has a subsequence converging locally uniformly to an analytic function. No limit vanishes identically because a cell containing zero is contained in the closed disk of radius $D$ and carries the stated positive integral.

Each limit has a zero in $|w|\le D$ because every translated lattice of zeros meets that disk. Its zeros are simple and separated by at least $\sigma$. Otherwise small disjoint circles around two too-close zeros, or one small circle around a multiple zero, would contradict the argument principle for the approximating functions. By (5) these same limits apply to $G$ as $n\to\infty$.

Finally, center the coordinates near any point $z_0$ of the annulus by taking $m$ nearest to $B|z_0|$ and $\phi=\arg z_0$. Its $w$-coordinate tends to zero uniformly. On any fixed bounded $w$-disk, Euclidean distances in $z$ and $w$ are comparable up to the factor $1/\sqrt B$, by the exponential formula. If the covering conclusion failed, one could choose a sequence with no zeros in $|w|\le D+1$, contradicting local convergence and the limit zero. If simplicity or separation failed, center at one offending zero. There would be two zeros counted with multiplicity tending to $w=0$, contradicting simplicity in the limit. This completes the proof.

The scale is sharp for this family. Disjoint disks about the zeros in a slightly larger annulus give $O(B)$ zeros there by the separation bound. Disks of radius $o(B^{-1/2})$ about those zeros cannot cover an annulus of positive area.

## 6. Locating and counting the zeros

Write $y=Bz$ and fix $R>0$. Throughout this section (2) holds and $\alpha$ is badly approximable. Define the sites
$$
 s_k=(k+1/2)\exp(i\pi-2\pi i\alpha(n+k+1/2)),\qquad k=1,2,\ldots .
$$
**Spiral theorem.** For all large $n$ and all sufficiently large $k\le (R+1)B$, there is a unique simple zero $y_k$ of $g_n(y/B)$ within a fixed constant distance of $s_k$. These account for all zeros with $M\le |y|\le RB$ for a fixed $M$. The constants can depend on $R$ and $\alpha$. Moreover
$$
 |y_{k+1}|-|y_k|=1+O(k^{-1/4}),\qquad
 \#\{z:g_n(z)=0,\ |z|\le r\}=Br+O_R(1)
$$
where the first estimate applies when both indices are in range, and the second is uniform over $0\le r\le R$, with multiplicities.

### Improving the model error

Put $\lambda_m=\log(b_{n+m}/B)=O(1/m)$. Uniformly on each fixed $w$-disk we have
$$
 G=T+\sqrt m\,(\lambda_m-1/(2m))T'+\frac{T'''}{6\sqrt m}+O(m^{-3/4}).
 \tag{6}
$$
Indeed, by (2), replacing $\log(b_{n+m+s}/B)$ by $\lambda_m$ costs $O(|s|/n)$ for $|s|\le m/2$. Use $\log(1+s/m)=s/m-s^2/(2m^2)+O(|s|^3/m^3)$ in the other factor in Section 4. Summation forward or backward gives, for $|j|\le m/2$,
$$
 \log A_j+\frac{j^2}{2m}
 =P_j+O(j^2/m^2+j^4/m^3),\qquad
 P_j=(\lambda_m-1/(2m))j+j^3/(6m^2).
$$
For negative $j$ the sum from $1$ to $j$ denotes the negative of the sum from $j+1$ to $0$. Taylor's formula for the exponential between $-j^2/(2m)$ and $\log A_j$ bounds the error in replacing $A_j$ by $e^{-j^2/(2m)}(1+P_j)$ by
$$
 C_3 e^{-c_3 j^2/m}\big(j^2/m^2+j^4/m^3+j^6/m^4\big).
$$
Here both endpoint exponentials have the Gaussian bounds from Section 4. The error summed with weight $e^{K|j|/\sqrt m}$ is $O_K(m^{-1/2})$, with exponentially small tails beyond the central range. The factor $m^{-1/4}$ gives (6) by termwise differentiation. By Section 5 and Cauchy's estimates all fixed derivatives of $T$ are locally bounded uniformly. In particular $G-T=O(m^{-1/2})$.

### Pairing the zeros

At model zeros in any fixed disk, $|T'|$ has a uniform positive lower bound. Otherwise a convergent subsequence from Section 5 would have a multiple zero. Likewise $|T|$ is bounded below on that disk outside any fixed neighborhoods of the model zeros. Indeed a limiting zero would force approximating zeros nearby by Rouché's theorem. Taylor's formula and the derivative bounds then give
$$
 |T(w)|\gg \min(1,\operatorname{dist}(w,w_*+\mathcal L)).
$$
These arguments use a slightly enlarged disk at the boundary. Thus every zero of $G$ in a fixed disk is within $O(1/\sqrt m)$ of a model zero. Conversely Rouché's theorem on circles of radius $K_1/\sqrt m$ about model zeros gives exactly one zero counted with multiplicity in each such circle for a sufficiently large fixed $K_1$.

Take $m=k$, $\phi=\arg s_k$. Then $\psi=\pi-\pi\alpha$ modulo $2\pi$, and $w_0=1/(2\sqrt m)$ is a model zero. Its image $m e^{i\phi+w_0/\sqrt m}$ differs from $s_k$ by $O(1/m)$. The pairing gives a simple zero $y_k=s_k+O(1)$. In fact every disk of any sufficiently large fixed radius about $s_k$ contains exactly this one zero for large $k$, since such a disk maps into $|w-w_0|=O(1/\sqrt m)$ and the other model zeros are separated from $w_0$.

Conversely let $y$ be a zero, with $|y|$ large and at most $RB$. Take $m$ nearest $|y|$ and $\phi=\arg y$. Then $w=\sqrt m\log(|y|/m)=O(1/\sqrt m)$. Its paired model zero is $w_*+pu+qv$ for integers $p,q$, with real part $(p+1/2)/\sqrt m$. Hence $p=O(1)$. In the $y$-plane this model zero has argument $\pi-2\pi\alpha(n+m+p+1/2)$ modulo $2\pi$ and radius $m\exp((p+1/2)/m)$. It lies within $O(1/m)$ of $s_{m+p}$. Thus $y=y_{m+p}$ by uniqueness, choosing the fixed radius large enough for both comparisons. Distinct sites with large indices are far apart. For $k>\ell$ the distance is at least $k-\ell$, and also $\gg\ell/(k-\ell)$ by the angular separation from bad approximability. This proves the pairing without duplication.

### Counting and radial order

For each fixed $M$, the central disk $|y|\le M$ contains $O_M(1)$ zeros uniformly in $n$. Indeed $g_n(0)=1$ and (2) bounds $|g_n(y/B)|$ on $|y|\le 2M$ by the convergent sum $\sum_{j\ge0}\sqrt{(j+1)!}(2M)^j/j!$. By Jensen's formula the number in $|y|\le M$ times $\log 2$ is at most the logarithm of this bound. The pairing and $|y_k|=k+O(1)$ now give the claimed count.

For the gap estimate use $\psi=\pi-\pi\alpha$ and write $T_m$ for the corresponding model. With $w_0=1/(2\sqrt m)$ put $Q_m=T_m'''(w_0)/T_m'(w_0)$. The actual $w$-zero differs from $w_0$ by $O(1/\sqrt m)$. Taylor expansion in (6) therefore gives its displacement as
$$
 -\sqrt m\,(\lambda_m-1/(2m))-\frac{Q_m}{6\sqrt m}+O(m^{-3/4}).
$$
Returning to $y$ gives $|y_m|=m+1-m\lambda_m-\Re Q_m/6+O(m^{-1/4})$. By (2) the increment of $m\lambda_m$ is $O(1/m)$ at fixed $n$. For the real parameter $m\ge1$, termwise differentiation yields
$$
 m\partial_m T_m=-T_m/4+T_m''/2-wT_m'/2.
$$
The local derivative bounds, the lower bound for $|T_m'(w_0)|$ and $m\,d w_0/dm=-w_0/2$ show $m\,dQ_m/dm=O(1)$. Thus $Q_{m+1}-Q_m=O(1/m)$. Subtraction proves the gap estimate, including eventual strict radial order.

### Exact indexing by a separating circle

One can even fix the bounded ambiguity in the numbering. For $m$ sufficiently large, $m\le(R+1)B$, set
$$
 h_m=\frac12-m\lambda_m-Q_m/6,\qquad
 \rho_m=m\exp(\Re h_m/m).
$$
Exactly $m$ zeros in the $y$-plane lie inside $|y|=\rho_m$, and none lie on it. Since $\rho_m=m+\Re h_m+O(1/m)$ and $|y_m|=m+1/2+\Re h_m+O(m^{-1/4})$, the zero $y_m$ is the $(m+1)$st in increasing order of modulus when $m+1$ is also in range.

To prove the count, let $\psi$ vary in (5) and denote the corresponding model by $T$. Put $d=\operatorname{dist}(0,w_*+\mathcal L)$. We have $1/(2\sqrt m)\le d\le D$, by the possible real parts and the cell diameter. We claim
$$
 |T'''(0)-Q_m T'(0)|=O(d).
$$
Indeed the model for phase $\psi$ is the fixed-phase model for $\psi_0=\pi-\pi\alpha$ translated in the imaginary direction by $i(\psi-\psi_0)\sqrt m$ in its argument. At a nearest zero the corresponding argument is $w_0+pu+qv$. By the transformation rule in Section 5, the ratio of the third to first derivatives there is
$$
 Q_m+\frac{3p}{\sqrt m}\frac{T_m''(w_0)}{T_m'(w_0)}+\frac{3p^2}{m}.
$$
The last two terms are $O(d)$ since $|p|/\sqrt m\le 2d$. Uniform derivative bounds from that nearest zero to the origin give the claim.

Insert $w=h_m/\sqrt m$ in (6) for each $\phi$. Taylor expansion at zero gives
$$
 G(w)=T(0)+\frac{T'''(0)-Q_mT'(0)}{6\sqrt m}+O(m^{-3/4})
     =T(0)+o(|T(0)|)
$$
uniformly, since $|T(0)|\gg d$. As $\phi$ varies over a full turn, $T(0)$ is a nonvanishing even periodic function of $\psi$ by pairing $j$ and $-j$. Its curve retraces itself and has winding number zero. Hence $G(w)$ has winding number zero as well. The removed term of index $m$ winds $m$ times, while the circle in $y$ has radius $\rho_m$. The argument principle gives the result.

**Numerical check.** The accompanying Python script tests (1) at $n=B^2$ for $B=32,64,128,256$ and every $16\le m\le2B$. All 900 sampled windings of the truncated series agreed with the predicted count at both mesh sizes. Newton iteration from the sites also gave strictly increasing radii within each run. These are floating-point diagnostics. The proofs above are independent of them.

\input{spiral.tex}

**Figure 1.** Computed zeros after rotating by $2\pi\alpha n$, for $B/2\le m<2B$. Both plots use the same scale, with circles of radii $1/2,1,3/2,2$. The increased density is visible even though the formula for $f$ stays fixed.

**AI disclosure.** OpenAI GPT-6 Codex developed the arguments and wrote this paper. This construction has not been checked in Lean or peer reviewed. Earlier affirmative answers are credited in Section 1.
