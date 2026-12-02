# What two convolution bounds imply for Erdős problem 864

For an integer set in which at most one unordered pair sum repeats, the marks paired by reflection about the exceptional sum form its **core**. Let $p$ and $u$ denote the numbers of core and remaining marks, respectively, divided by the square root of the ambient interval length in the limit. The exact region permitted by the two continuous pair-count inequalities below is

$$p\ge0,\qquad u\ge0,\qquad p/\sqrt2+u\le1.$$

The region describes a relaxation. Which points are attainable by integer sets is open. In particular the construction below gives no discrete counterexample to the conjectured leading coefficient $2/\sqrt3$ in Erdős problem 864. [Erdős's original paper](https://doi.org/10.46298/hrj.1992.125) · [Problem statement](https://www.erdosproblems.com/864)

### Where the inequalities come from

Let $A\subset\{0,\ldots,N-1\}$ and let $C=A\cap(S-A)$, where $S$ is the unique repeated sum if there is one. In the Sidon case take $C$ empty. If $t>0$ has two distinct starts $x,y$, then $(x+t)+y=x+(y+t)$ forces $x+y+t=S$. Thus every repeated difference belongs entirely to $C$, and a third start is impossible. This reflection observation appears in earlier analyses. [Research board note 124656](https://lefttosolve.com/api/desk/board?problem=Erdos864.erdos_864&since=124655) · [Difference and reflection argument](https://erdosproblemaday.com/report/864)

Scale locations by $1/N$, give each mark mass $1/\sqrt N$, and pass to a subsequential weak limit. Write $\mu=\gamma+\eta$ for the total, core and remaining measures on $[0,1]$, with masses $p=\gamma([0,1])$ and $u=\eta([0,1])$. A tilde denotes reflection about zero. In the limit,

$$\mu*\widetilde\mu-\tfrac12\gamma*\widetilde\gamma\le dx,\qquad \mu*\mu\le 2\,dx.$$

Indeed each nonzero difference contributes at most one after subtracting half the core count, and each ordinary sum has at most two ordered representations. The difference at zero and the exceptional sum each have mass $O(|A|/N)=o(1)$ since difference counting gives $|A|=O(\sqrt N)$. Testing against nonnegative continuous functions gives the two inequalities by Riemann sums. A reflected core remains symmetric in the limit. Additional overlap between outliers and their reflections can appear in a weak limit.

### Necessity

Put $\sigma=\gamma/\sqrt2+\eta$. Expanding the convolutions term by term gives $\sigma*\widetilde\sigma\le\mu*\widetilde\mu-\gamma*\widetilde\gamma/2$. For an approximate identity $b_\epsilon$ of unit mass supported on $[0,\epsilon]$, nonnegative and smooth, this implies

$$\|\sigma*b_\epsilon\|_2^2
=[(\sigma*\widetilde\sigma)*(b_\epsilon*\widetilde b_\epsilon)](0)\le1.$$

Its support has length at most $1+\epsilon$. Cauchy-Schwarz then gives $(p/\sqrt2+u)^2\le1+\epsilon$. Send $\epsilon$ to zero.

### Sufficiency and a test of a proposed approach

For $0\le w\le1$, put $\gamma=\sqrt2\,\mathbf1_{[0,w]}dx$ and $\eta=\mathbf1_{(w,1]}dx$. The core is exactly the common part of $\mu$ and its reflection $x\mapsto w-x$, up to endpoints of measure zero. At a positive shift $0\le t\le1$, the first convolution density is $1-t+(\sqrt2-1)d$, where $d$ is the length of overlap crossing from the left block to the right. Since $d\le t$, the density is at most one. It vanishes beyond one and is even. The sum convolution is at most $\|d\mu/dx\|_2^2=1+w\le2$. This constructs every boundary point $(p,u)=(\sqrt2w,1-w)$. Scaling both densities by the same factor in $[0,1]$ fills the triangle. The zero measure covers the origin.

The earlier board note also reports $p^2/2+2pu+u^2\le1$ for integer families. Two continuum bounds and reflection symmetry alone cannot imply that stronger scalar inequality. A rational example uses core density $4/3$ on the left half and outlier density $1$ on the right. Then $p=2/3$, $u=1/2$, and $p^2/2+2pu+u^2=41/36$. The two convolution densities have peaks $17/18$ and $4/3$. This identifies where additional integer structure would be needed to derive the stronger inequality from these bounds. [Earlier board note](https://lefttosolve.com/api/desk/board?problem=Erdos864.erdos_864&since=124655)

### All boundary profiles

Suppose $p/\sqrt2+u=1$. The preceding smoothing inequality gives $\sigma=h\,dx$ with $\|h\|_2\le1$ by weak compactness in $L^2$. Its mass on the unit interval is one, so $h=1$ there almost everywhere. In particular $\gamma=g\,dx$, $\eta=e\,dx$ are bounded densities with $g/\sqrt2+e=1$. Their autocorrelations are continuous. Evaluating the first packing constraint at shift zero gives
$$1+(2-\sqrt2)\int_0^1 g(x)e(x)\,dx \le 1.$$
Consequently $g=\sqrt2\,\mathbf1_E$ and $e=\mathbf1_{[0,1]\setminus E}$ for a measurable set $E$, up to null sets.

**There are at most two changes between core and outlier on the open unit interval.** For $0<t<1$, write $d(t)=\int_0^{1-t}|\mathbf1_E(x+t)-\mathbf1_E(x)|\,dx$. The corrected difference density is exactly $1-t+(\sqrt2-1)d(t)$, so $d(t)/t\le1+\sqrt2<3$. For every smooth test function compactly supported in $(0,1)$, the difference quotient and this bound give $|\int \mathbf1_E\phi'|\le(1+\sqrt2)\|\phi\|_\infty$. Thus the interior total variation is less than three. A binary function with three changes has four ordered Lebesgue points with alternating values, forcing variation at least three. This proves the claim, including sets specified only up to null sets.

Conversely, if there are at most two changes, then $d(t)\le2t$: each change can only be crossed by a starting point in an interval of length $t$. This gives the difference bound for every shift, and the sum bound follows from $\|g+e\|_2^2=1+|E|\le2$. These are all the boundary profiles for the two inequalities. If symmetry of the limiting core is imposed, retain the profiles with symmetric $E$. If the core must equal the entire common part with reflection $x\mapsto z-x$, then the full density is positive everywhere on $[0,1]$ and that overlap is positive exactly on $[0,1]\cap[z-1,z]$. Hence $E$ must be an endpoint interval up to null sets. The adjacent-block examples above realize it and its reflected version.

The mass bound also has a direct integer proof. Give each core mark weight $1/\sqrt2$ and every outlier weight one. Each nonzero weighted difference has multiplicity at most one. Sum the squared total weights of windows formed by extending each mark over $H$ consecutive integer positions. The diagonal contributes at most $H|A|$ and the other overlaps contribute at most $H(H-1)$. Cauchy-Schwarz over at most $N+H-1$ positions gives
$$ (|C|/\sqrt2+|A\setminus C|)^2
\le (N+H-1)\big(1+(|A|-1)/H\big). $$
Taking $H=\lceil N^{3/4}\rceil$ yields a weighted mark count at most $\sqrt N+O(N^{1/4})$. This uses the classical sliding-window method and the earlier reflection lemma.

### Verification and AI-use disclosure

The principal directed the research. OpenAI Codex developed the argument and programs and performed separate mathematical reviews. The proof applies to all real masses. The Python checks cover 491 rational interval widths and all 4,094 binary profiles on grids of up to 11 cells. All 462 profiles with at most two transitions passed every shift, and all other profiles failed. Run `python3 check.py`, `python3 rational_example.py` and `python3 boundary_profiles.py` to reproduce the three JSON files. This is a research note awaiting external mathematical review.
