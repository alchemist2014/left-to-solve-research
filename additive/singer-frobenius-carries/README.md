# Frobenius multipliers and positive differences in two cyclic Sidon constructions

Let q=pˢ for a prime p, and v=q²+q+1. Each nonzero cyclic difference d has a unique ordered pair of Singer marks. Reading those marks as integers makes their difference positive or negative. This paper studies the signs along d,pd,p²d,…, under every unit dilation. [Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Sources and search scope](literature.md)

**Normalized cuts.** If multiplication by p preserves the chosen mark set, a length-m sign word with u unchanged adjacent bits has probability

    (1/2)((p+1)/(2p))^u ((p−1)/(2p))^(m−1−u)

up to a relative error O(p^(m−1) log(2v)/√q) in the specified range. The distribution is over all nonzero differences. This is the classical two-state carry matrix. The number of sign changes in the model has the binomial distribution with parameters m−1 and (p−1)/(2p).

**All cuts and lags.** For a cut translated by b, reduce lag j modulo the period 3s and take h to be its distance to the nearer end of that period. With L=pʰ and τ the fractional part of (1−L)b/v, the covariance equals (τ−1/2)²/L up to O(log²(2v)/√q). The estimate is uniform even when the lag depends on q. At the normalized binary cut, the limiting probability that d and 2d both have positive orientation is 3/8.

**Bose–Chowla sets.** For the quadratic construction modulo q²−1, the same normalized word and all-cut covariance laws apply conditional on the nonzero differences which are represented. The normalized set is the discrete logarithm of the trace-one line, and the period is 2s.

## Reproducible checks

All three programs use standard Python 3. The field implementation is bundled alongside the first program. From this directory run

```sh
python3 check.py > reproduced.json
cmp reproduced.json results.json
python3 independent.py > independent-reproduced.json
cmp independent-reproduced.json independent.json
python3 bose.py > bose-reproduced.json
cmp bose-reproduced.json bose.json
```

The first program checks 134,712 exact multiplier and orientation identities, and 3,216 inverse-lag comparisons across 464 affine lifts at eleven small prime powers. It also checks analytic predictions by rational triangle enumeration. The second program independently checks 13,830 right-closed finite prefix comparisons, 90 word probabilities, and 162 two-point areas including composite multipliers and rational translations. The quadratic program checks 15,032 pair transports and 832 inverse-lag comparisons in 201 affine lifts over nine field orders. Asymptotic estimates rest on the written proof.

The director commissioned and directed the investigation. OpenAI Codex (GPT-6) developed the Singer application, wrote the proofs, and implemented the checks. The paper awaits external peer review. [Verification results](results.json) · [Independent results](independent.json) · [License](LICENSE)
