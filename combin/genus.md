# Combinatorics checks

## A370237, genus-three set partitions

Let R(m) count partitions of the cyclically labeled set of size m that have genus three and are reduced. A reduced partition has no singleton block and no cyclically adjacent elements in the same block. For each n the total number of genus-three partitions is

$$B_3(n)=\sum_{m=0}^n {2n\choose n-m}R(m).$$

This specializes Theorem 4.2 of Cori and Hetyei at their block-weight parameter y=1. Their substitution sends the reduced generating function R(t) to R(C(x)−1)/sqrt(1−4x), with C the Catalan series. To extract the coefficient, set t=C−1 so x=t/(1+t)^2. The formal residue for the coefficient of x^n in t^m/sqrt(1−4x) becomes the coefficient of t^(n−m) in (1+t)^(2n), since sqrt(1−4x)=(1−t)/(1+t) and dx/x=(1−t)dt/(t(1+t)). [Cori and Hetyei](https://arxiv.org/abs/1710.09992)

The C++ checker enumerates all reduced partitions in restricted-growth-string order, discarding a partial partition only when it contains consecutive equal labels, the first and last labels would agree, or its singleton blocks cannot all be extended using the remaining positions. Each partition is classified by the cycles of the predecessor-in-block map composed with cyclic succession. If there are b blocks and f cycles then b+f+6=n+1 is the genus-three condition.

| n | Reduced partitions examined | Genus-three reduced partitions | All genus-three partitions |
|---:|---:|---:|---:|
| 15 | 12,988,776 | 1,705,110 | 565,256,120 |
| 16 | 92,467,629 | 5,057,052 | 4,593,034,160 |
| 17 | 688,528,288 | 13,757,590 | 35,025,118,700 |

Exhaustive checks agree with the proposed closed form for every n from 8 to 17. Coquereaux and Zuber's paper presents the expression as conjecture (33), and the OEIS specifies that its published direct enumeration reached 15. These bounded checks leave the general conjecture open. Codex produced the code and calculation under the principal's direction. [Their paper](https://arxiv.org/abs/2305.01100) · [OEIS](https://oeis.org/A370237) · [Reduced-partition enumerator](genus_reduced.cpp) · [Independent lifting and formula check](check_genus.py) · [Output](genus-values.txt)
