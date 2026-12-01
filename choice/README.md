# Selecting the best offer under pairwise independence and a majority cycle with independent voter priorities

Jamar Johnson · December 1, 2026

This preprint addresses a [fixed-cutoff selection question](https://lefttosolve.com/p/mo-275026) and a [spatial voting question](https://lefttosolve.com/p/mo-76324). The results concern mathematical models of decisions with no recall and committees that vote on two priorities.

[Download the paper](selection-and-voting.pdf).

## 1. Picking the best of 20 offers

With 20 independent, identically distributed continuous scores, an optimally chosen constant cutoff picks the best offer **52.87%** of the time. Keep exactly the same distribution for every pair of scores and keep arrivals in random order. That same cutoff can then succeed only **28.65%** of the time. Even the best deterministic cutoff chosen for this weaker assumption guarantees just **35.09%**. A rule that uses ranks alone guarantees **38.42%** here. These are probabilities of taking the single best offer. The cutoff rule passes on every offer when none clears the threshold.

| Rule for 20 offers | Success under the specified assumptions |
|---|---:|
| Cutoff optimized for fully independent scores, evaluated under full independence | 52.87% |
| Same cutoff, worst case over pairwise-independent scores | 28.65% |
| Best deterministic cutoff against pairwise-independent scores | 35.09% |
| Pass on seven, then take the first new record, under either model | 38.42% |

![For twenty offers, the optimal independent-score cutoff drops from 52.87 percent success to 28.65 percent in the worst case under pairwise independence.](cutoffs.png)

### The original question

MathOverflow 275026 gives $\Pr(X\le x)=x^2$ on $[0,1]$ and the score $U=(X-1/2)^2$. Its posted question refers to the maximum $x$, while the comment and the existing two-draw Lean statement point to the maximum score. These objectives can disagree. We treat both under independent sampling and study robustness for the maximum-score objective. Carreira gives exact finite-sample formulas for precommitted rules. Esfandiari, Hajiaghayi, Lucier and Mitzenmacher already derive the independent fixed-threshold success objective and its asymptotic benchmark. [Left to Solve](https://lefttosolve.com/p/mo-275026) · [Question and comments](https://mathoverflow.net/questions/275026) · [Two-draw statement](https://github.com/lefttosolve2/open-math-agents/pull/146106) · [Carreira’s finite-sample formulas](https://arxiv.org/abs/1805.11556) · [Independent-score prior work, Theorem 3](https://proceedings.mlr.press/v108/esfandiari20a/esfandiari20a.pdf)

Let $n$ be the number of offers, $p$ the probability an offer clears the cutoff, and $K$ the number that clear it. For a continuous common score distribution, random order makes the first qualifying item the maximum with conditional probability $1/K$ given the unordered scores and $K>0$. In the source example $\Pr(U\le t)=2\sqrt t$ for $0\le t\le 1/4$, obtained by subtracting the CDF of $X$ at the two ends of the central interval. Thus the score threshold is $(1-p)^2/4$.

Under full independence the success polynomial is $G_n(p)=\sum_{k=1}^n {n\choose k}p^k(1-p)^{n-k}/k$. For $n\ge2$ the unique optimum is $p=z/(1+z)$, where $z$ solves
$$\sum_{k=1}^{n-1}{n-1\choose k}\frac{z^k}{k(k+1)}=1.$$
Indeed, differentiate the binomial expectation using consecutive differences of the payoff sequence $0,1,1/2,1/3,\ldots$. Dividing by $n(1-p)^{n-1}$ gives one minus the sum on the left, which crosses zero exactly once. For $n=1$ accept the sole offer. At $n=20$ the independent optimum uses $p=0.07443853$ and score threshold $0.21416601$.

For the largest raw $X$, the lower qualifying band has mass $l=p^2/4$. Given $K=k>0$, if at least one high-band offer appears, the maximum raw value qualifies, so the first qualifying item has probability $1/k$ of being it. The probability all $k$ qualifying items are low-band is $(l/p)^k$. In that case one can succeed only if all $n$ observations are low, then with probability $1/n$. The exact objective is therefore
$$H_n(p)=\sum_{k=1}^n\binom nk\frac{(p^k-l^k)(1-p)^{n-k}}{k}+\frac{l^n}{n}.$$
This polynomial gives an exact finite procedure for every $n$: evaluate it at 0, 1 and the real roots of its derivative in $(0,1)$, retain the maximizers, and convert to score thresholds as above. For two offers the optimum is $p=2/3$ under both interpretations, but the success probabilities are $2/3$ for the best score and $16/27$ for the largest raw value.

### Exact result under pairwise independence

Assume a known common continuous score distribution, exchangeable arrivals, and pairwise independence of the scores. A fixed threshold is declared before the distribution of higher-order dependence is chosen. For $n\ge2$, the best guaranteed probability of selecting the maximum among deterministic fixed cutoffs is
$$\max_p\inf_{\text{admissible laws}}\Pr(\text{select maximum})=\frac{n}{3(n-1)},\qquad p^*=\frac{2}{3(n-1)}.$$
The extremizing law may depend on the cutoff. The result does not optimize adaptive, privately randomized or forced-last policies. Caragiannis, Gravin, Lu and Wang already give a one-third prophet guarantee for expected monetary value under pairwise independence. The objective here is the probability of choosing the largest score. Sharp optimization from discrete moments also has extensive prior work. [Caragiannis and coauthors, Theorem 2](https://cs.au.dk/~iannis/publ/C104-wine21.pdf) · [Prékopa on moment linear programs](https://doi.org/10.1287/opre.38.2.227) · [Pairwise-independent selection](https://arxiv.org/abs/2310.05240) · [Discrete extremal distributions](https://research.uclouvain.be/entities/publication/bdebe243-ea92-49d0-b025-5b358c7965e2)

**Proof.** Write $\mu=np$. Pairwise independence gives $E[K(K-1)]=n(n-1)p^2$. For $p>0$, assign the size-biased law $Q(k)=k\Pr(K=k)/\mu$ on the positive integers. Its mean is $t=1+(n-1)p$ and the success probability is $\mu E_Q[1/K^2]$. Set $j=\lfloor t\rfloor$ and $d=t-j$. Convexity on the integer lattice shows that the minimum is
$$W_n(p)=np\left(\frac{1-d}{j^2}+\frac{d}{(j+1)^2}\right).$$
The piecewise-linear interpolation of $1/k^2$ is convex, so Jensen's inequality gives the lower bound, with equality for masses $1-d,d$ at $j,j+1$. At $t=n$ only $j=n$ has positive mass. At $p=0$ the rule always misses.

To recover a count law, put $\Pr(K=k)=\mu Q(k)/k$ at the positive atoms and put the remainder at zero. The remainder is nonnegative: among laws with mean $t$ the same adjacent-integer law also minimizes $E_Q[1/K]$. For the size-biased binomial count, $\mu E_Q[1/K]=\Pr(K>0)\le1$. Choose a uniform $K$-subset of positions to qualify. Every position then qualifies with probability $p$ and each pair jointly with probability $p^2$. Given the indicators, draw the scores independently from the original marginal conditional on the indicated side of the cutoff. Every pair now has exactly the joint law of two independent scores, the entire vector is exchangeable, and ties have probability zero. This attains the bound for the full scores.

Put $c=(n-1)p$. After removing the factor $n/(n-1)$, on $0\le c\le1$ the objective is $c(1-3c/4)$, with unique maximum $1/3$ at $c=2/3$. On $1\le c\le2$ it is $c(14-5c)/36\le49/180$. On later intervals the interpolated factor is at most $1/j^2$ and $c\le j$, with strict inequality in the resulting $1/3$ bound at and beyond $j=3$. This proves optimality, including $n=2$.

For a concrete extremizer at the robust cutoff with twenty offers, choose zero, one, or two qualifiers with probabilities $91/171$, $40/171$, and $40/171$. Pick their positions uniformly and draw the scores within their assigned bands as above. Each pair has independent scores, although more than half the lists contain no qualifying offer. The probability of taking the best is $40/171+(40/171)/2=20/57$.

For the rank comparison, fix any unordered set of twenty distinct scores. If the best appears in position $s>7$, the seven-observation rule succeeds exactly when the best of the preceding $s-1$ appeared in the first seven. Its success probability is $(7/20)\sum_{k=7}^{19}1/k=0.38420888\ldots$, independently of the score values. Both algorithms may finish empty-handed. [Figure for twenty offers](twenty-offer-cutoffs.pdf)

**Verification.** A separate rational checker enumerates all possible vertex supports of the count-law linear programs. Three moment equations including normalization imply that an extremal count law has support of size at most three. Supports with zero weights cover the degenerate cases. Across 380 programs with $2\le n\le14$ the minimum matched the formula. Direct enumeration also checked 5,460 ordered low/middle/high patterns (counting the five threshold settings at each size) for the raw-value interpretation, and a separate arrival-time sum checked the independent-score polynomial. [Exact checker](check_cutoff.py)

## 2. A majority cycle with two independent voter priorities

Suppose a committee is choosing between three plans that trade off two priorities. Each member has an ideal point $(X,Y)$ and votes for the nearer plan in ordinary Euclidean distance. Let $X$ have density $2x$ on the unit interval and let $Y$ be independent and uniform there. This gives a single log-concave population on a square. Take proposals $A=(.8,.59)$, $B=(.6,.59)$ and $C=(.6,.39)$.

| Head-to-head contest | Winning condition | Exact vote share |
|---|---|---:|
| A over B | $X>.70$ | 51% |
| B over C | $Y>.49$ | 51% |
| C over A | $X+Y<1.19$ | 52.1047% |

Every member has an ordinary distance ranking. The committee has no head-to-head winner. Whoever sets the order of two successive majority votes can make any of the three proposals the final winner. The example holds for a continuum electorate, with strict margins on all three comparisons.

### Which geometric assumption prevents this?

David Shor's question asks for conditions broader than rotational symmetry that ensure a Condorcet winner almost surely. Davis, DeGroot and Hinich established the classical directional-median theory. An existing Left to Solve submission gives a sufficient condition using central symmetry. We use the classical criterion and give a local test using only right triangles, followed by the explicit independent-coordinate example. [Original question](https://mathoverflow.net/questions/76324) · [Left to Solve](https://lefttosolve.com/p/mo-76324) · [Central-symmetry submission](https://github.com/lefttosolve2/open-math-agents/pull/152321) · [Davis, DeGroot and Hinich](https://www.cmu.edu/dietrich/sds/docs/davis/Social%20Preference%20Orderings%20and%20Majority%20Rule.pdf)

Assume every one-dimensional voter projection is atomless and has a unique median. Fix any orthonormal coordinate system. Let $c$ be the point formed by the two coordinate medians. If every directional median is the projection of $c$, the majority comparison of two proposals agrees with comparing their distances to $c$. Indeed, their perpendicular bisector defines a projection threshold. On the side containing $c$ the closer candidate receives strictly more than half whenever the radii differ. For equal radii the share is exactly half. Thus any menu with a uniquely nearest candidate has a strict winner. For independent candidates with a density, equal radii have probability zero.

Conversely, if a direction fails the criterion, every neighborhood of $c$ contains a strictly cycling right triangle with legs parallel to the chosen axes. Reverse the failing direction if needed so that more than half the electorate satisfies $u\cdot X<u\cdot c$, and reflect coordinate axes so that the components $u=(\alpha,\beta)$ are positive. Neither can be zero, since both axis medians are correct. Choose $o=(a,b)$ with its coordinates just below those of $c$. Then each of $X_1>a$ and $X_2>b$ has probability above one half, and continuity preserves the strict majority below $\alpha a+\beta b$ in the failing projection. For $h>0$ form the three proposals
$$A=(a+h\alpha,b+h\beta),\quad B=(a-h\alpha,b+h\beta),\quad C=(a-h\alpha,b-h\beta).$$
The winning regions are exactly those three half-planes. Choose $o$ near enough to $c$ and $h$ small enough to fit the neighborhood. Miller previously described why rescaling a triangle around its circumcenter preserves all voting sectors. Here the diagonal direction can be chosen from any failed median projection while keeping both legs parallel to prespecified axes. [Miller’s geometric analysis](https://userpages.umbc.edu/~nmiller/RESEARCH/CYCLES.PCS.pdf)

Since bisectors have zero mass, small independent perturbations of all three proposals preserve each strict win by dominated convergence. A candidate distribution that independently gives positive probability to every open set near $c$ will therefore produce a cycle with positive probability. This identifies the candidate-sampling assumption needed for the probability statement.

### How large is the cycle in the example?

For the equal-leg family above, use $\alpha=\beta=1$. At centers $(a,b)$ inside the square, the three shares in the displayed orientation are $1-a^2$, $1-b$, and $F(a+b)$, with $F(s)=\Pr(X+Y<s)$. Integrating $2x$ gives $F(s)=s^3/3$ for $0\le s\le1$ and $F(s)=s-2/3-(s-1)^3/3$ for $1\le s\le2$. A weakest winning share of at least $v$ is feasible exactly when $F(\sqrt{1-v}+1-v)\ge v$: the first two inequalities bound $a,b$ above and the last share is increasing in both. At the optimum take equality in both bounds and choose $h$ small enough to keep the proposals inside the square. The best minimum share for this oriented family is therefore the unique root, approximately **51.4159%**. This is a family-specific optimum. Caplin and Nalebuff previously derived supermajority bounds for broader spatial settings. [Caplin and Nalebuff](https://faculty.econ.ucsb.edu/~tedb/Courses/UCSBpf/readings/NalebuffCaplan.pdf)

**Verification.** An independent checker clips the square directly by each Euclidean distance bisector and integrates its linear density exactly over the resulting polygon. It matched all analytical shares on 722 grid menus. It also checked all 729 ways to perturb the six coordinates of the example independently by $-0.001$, zero or $+0.001$. Every election still cycled, with every winning share above 50.73%. [Geometry checker](check_vote.py)

Run `python3 check_cutoff.py` and `python3 check_vote.py` with standard Python 3 to reproduce the checks.

OpenAI Codex derived the calculations and prepared the checks under the project principal's direction. Both are written mathematical arguments with bounded independent computational checks. Neither has received peer review or a Lean verification.
