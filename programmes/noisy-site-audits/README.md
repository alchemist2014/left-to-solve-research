# When the most accurate infrastructure audit never reports two failures

Suppose an auditor wins credit for recovering the entire list of flagged sites correctly. With a small number of noisy pooled reports, **every audit that maximizes that score reports at most one flagged site**, even when several flags are a realistic possibility. This note identifies a finite parameter range where this happens, gives the exact best accuracy and computes the best protection an individual site can receive at that optimum.

## What the regional records establish

Nigeria’s Electrification Project reported 118,123 verified and paid connections from 180 commissioned mini-grids as of December 15, 2024. The Independent Evaluation Group describes an independent verification agent authorizing results-based grant disbursements. In the Dominican Republic, the distribution-grid modernization project reported rehabilitation work across 18 circuits in December 2019 and tracked service availability separately from energy recovery. Both programmes illustrate why an oversight body might care *which* sites have service problems. The sources document portfolio sizes and programme indicators. All flag rates, report-error rates, pooling arrangements and performance figures below are hypothetical. [Nigeria project status](https://documents.worldbank.org/en/publication/documents-reports/documentdetail/099123024214039631) · [Nigeria independent evaluation](https://documents.worldbank.org/en/publication/documents-reports/documentdetail/099112125104530562) · [Dominican Republic project status](https://documents.worldbank.org/en/publication/documents-reports/documentdetail/210871577154271744)

## Exact finite recovery probability

There are $n$ sites. Each has an independent flag of probability $0<p<1/2$. The auditor fixes $t$ possibly overlapping groups before receiving any answers. Each group's true answer is one if at least one member is flagged. Every answer independently flips with probability $0\le q<1/2$. One point is awarded exactly when the returned list equals the full set of flagged sites. The prior and error probabilities are known. Dependence caused by a common outage, strategic false reports and district-specific flag rates require other models.

**Theorem.** If $n\ge 2^t-1$, put $a=(1-p)^n$, $b=p(1-p)^{n-1}$ and $L_k=q^k(1-q)^{t-k}$, with $0^0=1$. The maximum probability of full recovery, over all designs and decoders, is
$$
S(n,t,p,q)=\sum_{k=0}^t {t\choose k}\max\{aL_k,bL_0\}.
$$
Every maximizer reports either zero flags or one. Consequently its probability of full recovery conditional on two or more actual flags is zero whenever that event has positive probability.

**Proof.** A site's signature is the $t$-bit column indicating which groups contain it. The noiseless output for a set of flags is the bitwise OR of its signatures. Fix any received word $y$ of weight $k$. If the decoder guesses the empty set, its contribution to unconditional accuracy from that word is exactly $aL_k$. Any particular nonempty set has prior probability at most $b$. The probability of receiving $y$ conditional on that set is at most $L_0$. Thus a nonempty guess contributes at most $bL_0$. A set of size at least two has prior *strictly* below $b$, so guessing it falls strictly below the displayed per-word bound.

Give a distinct site each of the $2^t-1$ nonzero signatures. Extra sites can repeat an existing signature, so every site can participate when $t\ge1$. For $y\ne0$, the decoder can guess the designated site whose signature is $y$, attaining $bL_0$. It can also guess the empty set. At $y=0$ the empty guess wins because $a>b$. This simultaneously attains every bound. Summing over words proves the formula. Randomization cannot raise a linear average above its upper bound, and any maximizer must attain the per-word bound for every word. This proves the assertion about every maximizer.

## The best chance for the worst-served site

Suppose the auditor must retain optimal full-record accuracy. For each site, measure the probability of naming it correctly **given it alone is flagged**, averaging over report noise and any preannounced random choice of design. Let
$$
A=\sum_{k=1}^t {t\choose k}\,\mathbf 1\{bL_0\ge aL_k\}.
$$
The largest achievable minimum of these site-specific probabilities is exactly **$AL_0/n$**. The design and its random assignment of sites must be known to the decoder.

**Proof.** Only the $A$ eligible received words can contribute a singleton guess at a full-accuracy optimum. For any such word, summing the correct singleton probabilities over all sites gives at most $L_0$, since the decoder's probabilities of naming those sites sum to at most one and each likelihood is at most $L_0$. The minimum site probability is bounded by the average, hence by $AL_0/n$. For attainment, use the construction above, choose the singleton whenever the scores tie, and randomly permute the site labels before forming the pools. Before permuting, each eligible word gives one designated site probability $L_0$ of being correctly identified. The permutation shares their sum equally over all $n$ sites without changing the full-record score.

For a single fixed deterministic implementation, sites that never appear among the decoder's possible answers have zero chance of being individually named. Drawing the assignment anew equalizes this chance across sites. It still leaves every configuration with multiple flags unrecognized as such.

## Two illustrations

Use $p=0.05$ and $q=0.10$ in both examples. At these settings, a singleton guess beats the empty guess precisely when at least two positive bits arrive.

| Illustrative portfolio | Reports | Best full-record accuracy | Best worst-site accuracy when it alone is flagged | Chance that at least two are flagged |
|---|---:|---:|---:|---:|
| 18 sites, matching the Dominican circuit count | 4 | 52.7321% | 40.0950% | 22.6477% |
| 180 sites, matching the Nigerian mini-grid count | 7 | 0.03785% | 31.8865% | 99.8976% |

In the 18-site case, **four reports are necessary and sufficient to reach 50% full-record accuracy**. The optima for zero through four reports are 39.7214%, 39.7214%, 41.0176%, 44.7054% and 52.7321%. To implement the four-report design, assign sites 1 to 15 the four-bit binary representations of 1 to 15. Give the three remaining sites any nonzero signatures. Decode a received word with two or more ones as its designated site, and all other words as clear. Permute the site labels uniformly before building the pools to get the stated worst-site guarantee. If escalation for multiple failures matters to an agency, its evaluation needs to score that decision explicitly. The earlier [threshold audit](../development-verification/README.md) treats that separate objective in a known-erasure model.

## Relation to the research question and checks

MathOverflow 451132 asks for the minimum number of nonadaptive OR tests for recovering an iid vector at a prescribed error probability, including a noisy variant. The theorem gives the finite optimum for a fixed report budget satisfying $2^t-1\le n$. It can be inverted for accuracy targets reached within this range. The unrestricted finite-budget question remains outside the result. Aldridge and Bay, Price and Scarlett address asymptotic full recovery in dense regimes. Chan and coauthors study noisy nonadaptive group testing. The proof above uses the classical maximum a posteriori decision rule. A targeted prior-work search did not establish priority for the finite formula or its fairness consequence. [Left to Solve](https://lefttosolve.com/p/mo-451132) · [Original question](https://mathoverflow.net/q/451132) · [Aldridge](https://arxiv.org/abs/1801.08590) · [Bay, Price and Scarlett](https://arxiv.org/abs/2006.01325) · [Chan and coauthors](https://arxiv.org/abs/1107.4540)

The checker enumerates all test matrices up to permutation of sites, including repeated and empty signatures. For each received word it tries every possible true flag vector as the decoder's answer. It maximizes exact-recovery probability first and singleton recovery among ties second, using integer arithmetic. It verifies both formulas on 3,546 designs and 5,256 design/parameter combinations, including noiseless, noisy and exact-tie cases. The largest check covers every seven-site, three-report design up to site relabelling at one prior/noise pair. Run `python3 check.py` to reproduce the checks and illustrative figures. These are written proofs with bounded computation. They have not been peer reviewed or formalized in Lean. Under the principal's direction, OpenAI Codex developed the argument, drafted this note and wrote the checks. Browser Use assisted with literature and public-record searches. [Executable check](check.py)
