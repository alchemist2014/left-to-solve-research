# Erdős #1100 and nearly dyadic subset sums

Let $g(k)$ be the largest number of coprime consecutive divisor pairs of a squarefree integer with $k$ prime factors. Its unrestricted exponential growth remains open. The flippable-pair construction gives a Fibonacci lower bound. A December 2026 preprint reports the earlier lower bound $F_{k+1}+k-2$ and its improvement to $2F_k+k-3$ for $k\ge3$. The classical upper exponential base is $3/2^{2/3}$. [Problem and discussion](https://www.erdosproblems.com/forum/thread/1100) · [Chevyrev, Searles and Slinko](https://arxiv.org/abs/1103.3938) · [December preprint and bounds](https://aixiv.online/problems/erdos-1100)

**Restricted theorem.** Divide all $k$ prime logarithms by a common positive scale. Suppose $d=k-r$ of the resulting weights equal $2^i+\epsilon_i$, $0\le i<d$, with $E=\sum_i|\epsilon_i|$. The remaining $r$ weights are arbitrary. The number $\tau_\perp$ of coprime consecutive divisor pairs is at most
$$
 3^r\lceil1+3E\rceil F_{d+1}+2^r-1,\qquad F_0=0,\ F_1=1.
$$
Consequently, when $r=o(k)$ and $\log(1+E)=o(k)$, the upper exponential base is at most the golden ratio. This proves a limitation on constructions using nearly dyadic weights. It gives no improved upper bound on unrestricted $g(k)$. Historical priority for the restricted estimate is unverified.

**Proof.** Fix a subset $T$ of the $r$ exceptional weights with sum $s_T$. Its layer consists of $s_T+j+e_j$ for $0\le j<2^d$, where the binary support of $j$ specifies the selected dyadic weights. The errors $e_j$ lie in an interval of length $E$. The $j$-th point in sorted order, indexing from zero, is therefore between $s_T+j+\min e$ and $s_T+j+\max e$. Each within-layer gap is at most $1+E$. A larger global gap separates complete layers, so there are at most $2^r-1$ such gaps.

For a remaining coprime consecutive pair with ordered layer labels $T,U$, the sets $T,U$ are disjoint, giving at most $3^r$ choices. Its binary indices $j,j'$ have disjoint supports. The integer $h=j'-j$ lies in a translate of $(-E,1+2E]$, giving at most $\lceil1+3E\rceil$ choices. For each $h$, the number $B_d(h)$ of ordered disjoint binary pairs with difference $h$ is at most $F_{d+1}$. Indeed $B_0(h)=\mathbf1_{h=0}$, and examining the lowest bit gives
$$
 B_d(2t)=B_{d-1}(t),\qquad B_d(2t+1)=B_{d-1}(t)+B_{d-1}(t+1).
$$
Each adjacent value pair $(a,b)$ gives the children $(a,a+b)$ and $(a+b,b)$. Inductively, the larger and smaller entries are bounded by $F_{d+1}$ and $F_d$, respectively. This proves the bound.

The binary difference count is classical. The two disjoint index sets specify the positive and negative digits of a signed binary expansion. Thus for $|h|<2^d$, $B_d(h)$ is the term at $2^d-|h|$ of Stern's diatomic sequence, as in [Monroe](https://arxiv.org/abs/2108.11495). A related shifted construction appears in [Chevyrev, Searles and Slinko, Section 3](https://arxiv.org/pdf/1103.3938). The interest here is the upper bound under perturbations and multiple exceptional shifts.

The base is sharp for this class when one exceptional weight is allowed. Starting with $(B_0(0),B_0(1))=(1,0)$, repeatedly select the child retaining the larger parent entry. This attains $B_d(h)=F_{d+1}$ for some $h\ge0$. Adjoin $h+1/2$ to the exact dyadic weights. Each disjoint binary pair $j,j'=j+h$ gives adjacent subset sums $j'$ and $j+h+1/2$, with disjoint sets of indices. Finally approximate large common multiples of the weights by prime logarithms. For a target logarithm $x$, Bertrand's postulate applied to $\lfloor e^x\rfloor$ gives a prime with logarithm in $(x,x+\log 2)$. Taking the common scale large makes all primes distinct, preserves the subset order (original spacing at least $1/2$), and makes $E$ arbitrarily small. Thus the restricted maximum has exponential base exactly $\varphi$ when a sublinear exceptional budget includes one weight.


## Exact maximum with a separated shift

An exact calculation narrows the restricted statement. Let $d\ge1$, allow one additional normalized weight $w>0$, and suppose $\operatorname{dist}(w,\mathbb Z)>E$. Write $w=h+\rho$ with $h$ integral and $0<\rho<1$. Then the exact count of disjoint adjacent pairs is
$$
 \begin{cases}
 B_d(h)+B_d(h+1)+L(h),& 0\le h<2^d,\\
 d+1,& h\ge2^d,
 \end{cases}
$$
where $L(0)=0$ and $L(h)=1+\lfloor\log_2 h\rfloor$ for $h>0$. The maximum over this class for $k=d+1$ weights is
$$
                   F_{d+2}+d-1=F_{k+1}+k-2 .
$$
The formula concerns the separated one-shift class only. The [reported unrestricted construction](https://aixiv.online/abs/2612.01047) exceeds this value for $k\ge5$.

Indeed every pairwise difference changes by at most $E$ from the unperturbed value. All comparisons have the same sign as in the model with no errors. Merge the integers $0,\ldots,2^d-1$ and their translate by $h+\rho$. The two types of cross-layer adjacency have binary-index differences $h$ and $h+1$. Their exact disjoint counts are the first two terms of the formula. Adjacent pairs within the translated layer share the extra index. In the initial run of untranslated integers, the disjoint adjacent pairs are $2^i-1,2^i$ for $2^i\le h$. Beyond the overlap range there are $d$ disjoint pairs in the first layer and one disjoint bridge to the second.

For $h<2^{d-1}$ the adjacent-value bound gives $B_d(h)+B_d(h+1)\le F_{d+2}$, and $L(h)\le d-1$. For $2^{d-1}\le h<2^d$ the first binary choice in the adjacent-value recursion is the right child of $(1,0)$, again $(1,0)$. The remaining $d-1$ choices give a sum at most $F_{d+1}$. Since $F_d\ge1$ this saves the extra unit needed for $L(h)=d$. The case $h\ge2^d$ is immediate.

Take $h=\lfloor2^d/3\rfloor$, whose $d$-bit expansion begins with zero and alternates. The children alternate left and right, retaining a larger entry at every step. They attain the sum $F_{d+2}$ and $L(h)=d-1$. Taking $\rho=1/2$ and approximating by prime logarithms as above preserves the strict separation. This yields the maximum for squarefree integers as well as for abstract weights.

More generally, suppose $E<1$ and the differences $s_T-s_U$ for all distinct disjoint exceptional labels have distance greater than $E$ from the integers. Then
$$
              \tau_\perp \le d+\frac{3^r-1}{2}F_{d+2}.
$$
Indeed only the empty layer can contribute internal disjoint pairs. For every unordered pair of disjoint distinct labels, delete all other layers. Deletion preserves all original adjacencies between those labels, and the two-layer calculation bounds their cross count by $F_{d+2}$. There are $(3^r-1)/2$ such unordered pairs.

The [integer checker](check.py) computes disjoint pairs from sorted subset sums, checks the signed-difference recurrence and scans every offset through $2^d+1$ for $1\le d\le10$. It also checks small perturbed weight systems with one or two arbitrary exceptional weights. See the [log](check.log).

**AI disclosure.** OpenAI GPT-6 Codex agents developed the arguments, checks and text. The argument has not been formalized in Lean.
