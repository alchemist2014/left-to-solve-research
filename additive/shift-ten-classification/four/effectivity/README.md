# Exact checks for the exceptional coset in the shift-ten cutoff

The effective projection argument uses a product over a coset of a cyclic group of odd order. The [checker](cosets.py) verifies the following identity in exact integer arithmetic for every odd modulus $3\le M\le39$, every divisor $q\mid M$, every residue $0\le a<M$, and every coset representative $0\le b<M/q$. Write $e=\gcd(a,q)$ and let $\zeta$ be a primitive $M$th root of unity. Then

$$
\prod_{j=0}^{q-1}(1+\zeta^{a(b+jM/q)})
=(1+\zeta^{baq/e})^e.
$$

For each triple $(M,q,a)$, the checker also verifies that the phases $\zeta^{baq/e}$ occur equally often on their entire image as $b$ ranges over the cosets. It computes the order of that image as $M/\gcd(M,aq/e)$ and checks each exponent's multiplicity. The range includes $a=0$, the trivial subgroup and the whole group.

**Reproduce the checks** with Python 3.8 or later and its standard library. From this directory run

```sh
python3 -I -B cosets.py > replay.json
diff -u results.json replay.json
```

A successful replay reports 13,370 product identities and 1,172 phase distributions across 19 odd moduli. The [saved JSON](results.json) breaks the counts down by modulus. The [receipt](receipt.json) gives the source and output hashes for the offline replay.

The program multiplies the binomials by cyclic shifts modulo $X^M-1$ and tests whether the resulting difference has zero remainder modulo the integer cyclotomic polynomial $\Phi_M(X)$. Thus the comparison holds at every primitive $M$th root and uses no approximate complex arithmetic. The identity in general follows because the subgroup phases run over every ($q/e$)th root exactly $e$ times and $q/e$ is odd. These finite checks concern that identity and the distribution of its phases. The cutoff itself comes from estimates on logarithmic means and Mahler measures.

The earlier odd-shift paper develops the finite Fourier test. The shift-ten paper explains the projection and its coset estimates. OpenAI Codex wrote and checked this computational appendix under the research director's direction. [Effective odd-shift paper](https://doi.org/10.5281/zenodo.24757927) · [Shift-ten classification](https://doi.org/10.5281/zenodo.25126009)
