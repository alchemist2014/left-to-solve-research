# Two-block projection and the rounded rate

This file covers the finite projection argument in “The threshold for the common-word estimate.” Here $X,Y$ are finite sets, $C\subseteq X\times Y$, and $M=|C|$. Either block may be empty in the incidence lemmas. The ambient types need no order or finiteness assumptions.

## Proven statements

For $x,z\in X$, let $N(x,z)=\{y\in Y:(x,y),(z,y)\in C\}$. In the namespace `Projection`, `sum_columns` counts the pairs of $C$ by their second coordinate. The lemma `sum_pairs` counts ordered pairs of distinct first coordinates in each column by their common second coordinates. Applying `degree_bound`, namely $2b\le2+b(b-1)$, gives `incidence_bound`

$$
2M\le 2|Y|+\sum_{x,z\in X,\ x\ne z}|N(x,z)|.
$$

The theorem `two_block` assumes only $|N(x,z)|\le2$ for distinct first coordinates in addition to containment. It yields

$$
M\le |Y|+|X|(|X|-1).
$$

The lemma `common_bound` derives the neighbor condition in any additive commutative group. Assume $f$ and $g$ are injective on $X$ and $Y$, respectively, and a finite set $A$ contains $f(x)+g(y)$ for every $(x,y)\in C$. Assume also that every nonzero ordered difference in $A$ occurs at most twice. Each common neighbor maps injectively to the ordered pair $(f(x)+g(y),f(z)+g(y))$ of difference $f(x)-f(z)\ne0$. No global injectivity of the combined map is needed for this step.

With $|X|=q^J$ and $|Y|=q^{B-J}$, `admissible_projection` proves

$$
M\le q^{B-J}+q^J(q^J-1).
$$

For $a$ positions of weight one and $c$ of weight two let $B=a+2c$. Select $J=\lfloor B/3\rfloor$ when $a>0$, and $J=2\lfloor c/3\rfloor$ otherwise. The lemma `attainable` proves there are counts $i\le a$ and $j\le c$ with $i+2j=J$. The lemma `cubic_bound` and theorem `admissible_rate` give the following exact inequality for every integer $q\ge2$ under the preceding additive and size hypotheses.

$$
M^3\le8q^{2B+r},\qquad
r=\begin{cases}2 & a>0,\\4 & a=0.\end{cases}
$$

For $M>0$, taking logarithms yields $\log_q(M/2)\le 2B/3+r/3$. This logarithmic reformulation is explanatory. The formal result is the integer inequality.

The proofs take the additive decomposition, the separate injections, the admissibility of the mark set, and the block sizes as hypotheses where indicated. They do not construct the codes or prove the later averaging, arithmetic-geometric mean, asymptotic threshold, or diameter arguments.

## Reproducibility

The standalone source `Projection.lean` imports Mathlib. The text file `Projection.headers.txt` fixes five definitions and ten proof statements. The local checker compared the normalized source and all fifteen headers, including an exact comparison of the definitions. It used the imported `sanitize`, `frozen_statements`, `lint`, and `compile_lean` functions of `scripts/leanloop.py`. It appended one `#print axioms` query per proof to a temporary copy and compiled that copy in bubblewrap with two Lean threads at nice level 19. The versions were Lean 4.33.1, platform checkout `9097e2f90e66`, and Mathlib `0df444a360ea`.

## Independent finite checks

Direct enumeration covered all 74,963 relations with each block of size zero through four. The ordered-pair count and general incidence bound held in every case. All 59,591 relations with the two-neighbor condition satisfied the projection bound. Using integer marks $x+5y$ with zero-based block indices, 16,538 relations gave admissible images. All met the two-neighbor condition. At the maximal allowed right side of the projection bound, direct integer arithmetic verified the cubic inequality for all 122,412 choices $0\le a,c\le100$, $2\le q\le13$. These checks are independent of the formal proofs.

## SHA-256

```text
c00dbfd44745264e05ee88344af0a7b8989740eb6358c46273cac8f0ef82aff2  Projection.headers.txt
bc0f8fd0ac7586a77ab7c1f89d9fd4e828f4f9c962b16ba67d3e62e38535965c  Projection.lean
```

## Compiler output

The ten results passed with no errors or warnings. All axiom dependencies belong to the standard set of propositional extensionality, classical choice, and quotient soundness.

```text
'Projection.sum_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.sum_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.incidence_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.two_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.common_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.admissible_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Projection.attainable' depends on axioms: [propext, Quot.sound]
'Projection.cubic_bound' depends on axioms: [propext, Quot.sound]
'Projection.admissible_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Finite enumeration source

This auxiliary Python 3.10+ check uses only the standard library.

```python
from collections import Counter
from itertools import combinations, product

def all_relations():
    relations = capped = additive = 0
    for nx, ny in product(range(5), repeat=2):
        X, Y = range(nx), range(ny)
        for masks in product(range(2**nx), repeat=ny):
            relations += 1
            size = sum(mask.bit_count() for mask in masks)
            degrees = [mask.bit_count() for mask in masks]
            pairs = [sum(bool((mask >> i) & 1 and (mask >> j) & 1)
                         for mask in masks) for i, j in combinations(X, 2)]
            assert sum(m * (m-1) for m in degrees) == 2 * sum(pairs)
            assert size <= ny + sum(pairs)
            good = max(pairs, default=0) <= 2
            if good:
                capped += 1
                assert size <= ny + nx * (nx-1)
            marks = {i + 5*j for j in Y for i in X if (masks[j] >> i) & 1}
            differences = Counter(a-b for a in marks for b in marks if a!=b)
            if max(differences.values(), default=0) <= 2:
                additive += 1
                assert good
    return relations, capped, additive

def rounding():
    checked = 0
    for a, c in product(range(101),repeat=2):
        B = a + 2*c
        J = B//3 if a else 2 * (c//3)
        r = 2 if a else 4
        j = min(c,J//2)
        assert 0 <= J-2*j <= a
        for q in range(2,14):
            M = q**(B-J) + q**J * (q**J - 1)
            assert M**3 <= 8 * q**(2*B+r)
            checked += 1
    return checked

print('relations, capped, additive', *all_relations())
print('rounding', rounding())
```
