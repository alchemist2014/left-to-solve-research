# Empty windows and a convex comparison law for gaps in dense Sidon sumsets

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Exact results](results.json)

For an integer Sidon set of size n and diameter d, let h=n⁻¹ᐟ²+(d/n²−1)₊. If the gaps between consecutive unordered pair sums are g, the number of empty integer windows of length u is H(u)=Σ(g−u)₊. For 2≤u≤1/h we prove uH(u)/n²≥2−O(√(uh)). Each gap moment of fixed order p>2 grows at least as fast as a constant times h²⁻ᵖ when h tends to zero. Every convex statistic in this regime has an asymptotic lower comparison with an integer law having probabilities 1/3 at 2 and 8/[k(k²−1)] at k≥3.

For uniform cuts of a cyclic Sidon set of order m≤n², the expected excess reaches thresholds of order n. The transfer bound in Corollary 4 applies to every subset retaining the first mark. At arbitrary moduli with m/n² tending to a fixed c≥2, the largest possible limiting probability of a single first mark equals 1−1/c. Yu previously proved the square-gap logarithmic bound, using the endpoint-counting method on which the present estimates build. The full Erdős problem 153 and sharpness of the comparison law remain open. [Yu's preprint](https://doi.org/10.5281/zenodo.24701351) · [Original paper](https://doi.org/10.1006/jnth.1994.1040)

OpenAI Codex developed the written argument and checking programs under the author's direction. The finite tests use exact arithmetic. The analytic statements are proved in the manuscript. Human peer review and scientific priority remain open.

## Reproduce

Use Python 3.10 or later from this directory.

```sh
python3 check.py > /tmp/sidon-gap-moments-results.json
diff -u results.json /tmp/sidon-gap-moments-results.json
python3 audit.py > /tmp/sidon-gap-moments-audit.json
diff -u audit.json /tmp/sidon-gap-moments-audit.json
```

The verifier tests every normalized integer Sidon parent of size at least two in [0,18] and cyclic parents through modulus 31 in its near-perfect range. Singer examples at prime orders 43, 73, 127 and 251 give twelve additional presentations. It counts actual gaps, checks the clipping estimates at 193,653 threshold-and-position pairs, tests 52,496 cyclic averaged inequalities and 78,056 cut-to-mark bounds, and checks the comparison-law masses through 1,024. The included Singer helper enumerates and verifies a cyclic difference set for each of the four primes. All package contents are available under [CC BY 4.0](LICENSE).

The arbitrary-modulus sweep checks 2,693,336 finite transfer inequalities and 97,810 optimized bounds. A separately written verifier independently checks 2,158 cyclic parents, its finite cutoffs and twelve embedded difference sets. [Independent checker](audit.py) · [Independent output](audit.json)
