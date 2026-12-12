# Sidon subsets of sets with at most two representations of each difference

Sárközy and Sós, Problem 6.3 in *On Additive Representation Functions* (1997), ask how large a Sidon or a B₂[2] subset can be selected when every positive difference in the original integer set occurs at most twice. A B₂[g] subset permits at most g unordered representations of any sum, counting diagonal pairs.

* For n marks, the paper proves a Sidon-subset guarantee of order n^(2/3)(log n)^(1/3) and a B₂[2]-subset guarantee of order n^(7/10)(log n)^(1/5).
* For fixed g the proved exponents are (3g+1)/(4g+2) on n and 1/(2g+1) on the logarithm.
* For every n, the paper constructs admissible n-mark parents in which all Sidon subsets have size at most C n^(5/6)(log(2n))^(1/6). Lewko and Lewko already ruled out a positive-proportion guarantee for every fixed g. The power 5/6, up to a subpolynomial factor, already follows by combining the random construction of Cilleruelo and Tesoro with the random Sidon theorem of Kohayakawa, Lee, Rödl and Samotij. The manuscript derives the displayed logarithmic factor by controlling overlapping translates and applying Duke–Lefmann–Rödl. The optimal exponents remain open.

## Reproduction

The LaTeX source and compiled manuscript accompany four standard-library Python programs. Run these commands from the source directory.

~~~sh
python3 -B check.py | cmp - results.json
python3 -B interval.py | cmp - interval.json
~~~

The first program checks all admissible translated sets of diameter at most 14, plus three larger symmetric examples. For 2,117 sets it checks reflection counts, truncation, and intersections of forbidden edges. It runs 12,945 truncation tests and 13,851 edge-pair comparisons. The second program enumerates the equal-difference configurations on intervals of lengths 4 through 25 and independently compares them with bit-shift difference multiplicities on all 16,368 subsets of intervals of lengths 4 through 13. The finite tests exercise the combinatorial identities. The asymptotic bounds are established by the written proofs.

The principal directed the research. OpenAI Codex (GPT-6) developed the arguments, implemented the checks, and drafted the manuscript. Lean 4.33.1 verifies the reflection-fiber extraction step, its extension to input cap three, and an explicit failure of that selection rule at cap four. The asymptotic bounds have written proofs and await external peer review. [Formal proof and finite checks](lean/README.md)

[Original problem, p. 144](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=16) · [Duke–Lefmann–Rödl](https://doi.org/10.1002/rsa.3240060208) · [Kohayakawa–Lee–Rödl–Samotij](https://doi.org/10.1002/rsa.20496)

The manuscript also gives a bound uniform in the input cap b, including when b grows with n. For k=g+1, Y=bn and X=n^(k−1)/b^(3k−1), it guarantees at least c_k n Y^(−k/(4k−2)) [log(2+X)]^(1/(2k−1)) points. For fixed b this gives the exponents above. Two reflection matchings on their common marks form a forest since the composition of two distinct reflections is a nonzero translation. This supplies the intersection bound needed in the general case. The finite-field Walsh construction gives the upper bound O_g(n loglog n/log n) for each fixed output cap g, quantifying the earlier qualitative obstruction of Allison and Mark Lewko.

~~~sh
python3 -B general_caps.py | cmp - general_caps.json
python3 -B lewko_field.py | cmp - lewko_field.json
~~~

The first additional program tests all 4,096 normalized sets through diameter 12, including 558,106 nontrivial intersections of different matchings. The second was written independently and includes all 667,590 unordered differences on the complete 1,156-mark construction at k=4 and q=17.

## Earlier observation and subsequent result

At difference cap two the reflection fiber is a symmetric Sidon set. [Forey, Fresán and Kowalski, Section 1](https://people.math.ethz.ch/~kowalski/algebraic-sidon-sets.pdf#page=1) already observe that choosing one point from each noncentral pair of such a set yields a Sidon subset. A [subsequent paper](https://doi.org/10.5281/zenodo.25131730) studies the extra constraints from exterior points. In particular, if exactly three points have no partner at a sum and its fiber has f ≥ 5 points, the largest B₂[2] subset of the entire cap-two parent has size floor(f/2)+5. The proof of existence is written and uses a finite calculation in the general case.
