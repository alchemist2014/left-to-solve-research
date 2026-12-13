# Perfect-power moduli for the digit step

This is a technical companion to [Cinna Davis's construction](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks/construction.md). It gives an alternate choice of digits. Davis's project answered the unrestricted block question. The progressions used there come from [our earlier paper](https://doi.org/10.5281/zenodo.24808802).

## A square modulus for two summands

Fix q ≥ 2 and let D be any positive common multiple of 1 through q−1. Take an integer p > 2D coprime to D. Use modulus p², and at color i from 1 to q use the first p+D multiples of D+ip, beginning with zero and taking least nonnegative residues. Each pair of different colors covers all residues under either addition or subtraction. One can even use just p terms for color q. No smaller **common** width works for these particular progressions.

Here is a precise two-color computation, an application of classical rotation gaps. Take p ≥ 2 and integers v,g each coprime to p. Write v ≡ gd mod p with 1 ≤ d ≤ p/2. For the color pair i>j take v=D+jp, g=i−j and d=D/g. For 0 ≤ l ≤ p−d and 0 ≤ r ≤ d consider

    (v+gp)x + vy mod p²,   0 ≤ x < p+l,   0 ≤ y < p+r.

The missing set has exactly (p−d−l)(d−r) residues. Changing the sign of the y term translates the whole set by −v(p+r−1). In particular the minimum equal coefficient width for either sign is p+d. Consecutive colors need p+D. In an ordered pair i>j the second color alone needs the extra d coefficients if the first uses p.

**Proof.** Every target has unique coordinates va+gpb with 0 ≤ a,b < p. Reduce modulo p to determine a, subtract va, divide by p and solve for b modulo p. A hit requires and suffices that x+y=a+kp and x+kd ≡ b mod p for some integer k. If b ≤ a use x=b and y=a−b. If b>a and b<d+l and b−a ≤ d, use x=p+b−d and y=a−b+d. In the other cases with b−a>d−r and b≥d, use x=b−d and y=p+a−b+d. These choices cover the complement of

    b ≥ d+l,   1 ≤ b−a ≤ d−r.

Under these two conditions a ≥ l+r. The sum bound restricts k to 0 or 1. For k=0 one has 0 ≤ x ≤ a < b. For k=1 one has b < x+d < b+p by the two width bounds. Both contradict the required congruence. Counting the missing coordinates proves the formula. At width p+d−1 one missing choice is (a,b)=(p−2,p−1). Smaller widths fail by inclusion. This gives the asserted common minimum. Exchanging the generators and changing the sign of g deals with an initial residue d>p/2 by replacing d with p−d.

**Earlier mathematics.** This computation also follows from the three-gap theorem with multiplicities, for instance [Taha, Theorem 2](https://arxiv.org/pdf/1708.04380#page=3). Normalize by multiplying by the inverse of v modulo p². The two generators become 1+pt and 1, with dt ≡ 1 mod p. For the first p multiples of 1+pt, the circular successor of index x is x+d modulo p. The clockwise gaps are p+d when x+d<p and d otherwise. This rule gives one cycle because d is coprime to p, and these positive gap lengths sum to p². The next l terms split l distinct long gaps into p and d. Adding an interval of length p+r therefore misses d−r positions at each of the p−d−l remaining long gaps. We make no originality claim for this gap calculation.

## A direct construction for every fixed order h ≥ 2

We use Davis’s signed Vandermonde columns and lattice rounding, replacing the diagonal matrix of distinct moduli by a bidiagonal matrix. Keep q ≥ h fixed. Let V run through signed h by h matrices of distinct Vandermonde columns (1,i,…,i^(h−1)) with 1 ≤ i ≤ q. Choose a positive integer D divisible by every absolute determinant. Let N have D on the subdiagonal, zero elsewhere. For an integer p ≥ 2 coprime to D put

    wᵀ = (D^(h−1), D^(h−2)p, …, p^(h−1)),
    B = pI − V⁻¹NV.

For each color use the multiples of its unsigned column dotted with w, reduced modulo p^h. Let M be the largest absolute row sum of V⁻¹NV over all choices, using the sum of absolute values in each row. Coefficients 0 through p+M−1 suffice for every choice of distinct colors and signs.

Indeed B is integral by the adjugate formula, has determinant p^h by similarity to a triangular matrix, and wᵀVB = p^h times the last row of V. Each entry of wᵀV is a unit modulo p^h since it reduces to ±D^(h−1) modulo p. So every residue has an integer lift x under wᵀV. Put a=floor((p+M)/2). Subtract from x the product of B with the componentwise nearest integers to B⁻¹(x−a1), rounding halves up. The result has the same residue. Each coordinate minus a lies between −(p+M)/2 inclusive and (p+M)/2 exclusive. For the upper bound, the pI contribution is strictly below p/2. Integrality puts all coordinates in the claimed interval. No prime assumption on p is used.

**A smaller denominator.** It suffices to take D=(q−1)! even when a full determinant does not divide that number. For the selected unsigned indices I let ℓⱼ be the Lagrange polynomial taking value one at j and zero at the others. Its coefficients give row j of V⁻¹. If vᵢ is column i, then N vᵢ=(D/i)(vᵢ−e₁). The entry of V⁻¹NV in row j and column i is therefore D(ℓⱼ(i)−ℓⱼ(0))/i. The denominator of that divided difference divides the product of |j−k| over k in I other than j, since subtracting the constant term makes the numerator polynomial divisible by its variable. The product divides (j−1)!(q−j)!, hence (q−1)!. Changing column signs only conjugates the matrix by a diagonal sign matrix.

This changes only the modular part of the external argument. For fixed q and h the cover has p+O(1) coefficients and modulus exactly p^h. One can still take p≡1 modulo D, preserving the bounded spacing used in the cardinality adjustment. The endpoint digits, carry corrections, counting and limiting argument then work as in the cited construction.

## Scope of the checks

* [Combined Lean file](square/Combined.lean#L294). Seventeen checks include the eleven earlier interval lemmas. The specialization uses the slightly larger coefficient interval [−D,p+D) and p=tD+1. It proves the exact sum and difference interval identity from elementary conditions on the supplied digit sets and progression data.
* [Sharp width](sharp/SharpWindow.lean#L97) and [rectangular coverage](sharp/SharpWindow.lean#L104). Ten further checks cover the equivalence for arbitrary coprime parameters and the pointwise criterion for hits. The [extended Lean file](count/Count.lean#L182) retains these ten theorems and adds three more to prove the exact missing count for both signs. See the [bijection and replay instructions](count/README.md).
* [Signed covers and interval identities](square/tests.md) and [width and complement checks](sharp/tests.md) describe the independent computations. The general order h argument, the parameter selection and the limit are written mathematics.

The [higher-order checker](order/test.py) verifies the kernel congruences and directly forms the residues with the factorial denominator. It covered [488 signed choices on ten examples of orders 3 to 5](order/results.json), including 8,903,592 residue targets counted with multiplicity across tests. This tests the modular step only. Some small examples have substantial coefficient overhead. Run `sh order/replay.sh | diff - order/results.json` from this directory on Linux with bubblewrap.

For the original two formal files use Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. From this directory, replay each separately.

```sh
python3 -I square/replay.py > CheckSquare.lean
lake env lean CheckSquare.lean
python3 -I sharp/replay.py > CheckWidth.lean
lake env lean CheckWidth.lean
```

OpenAI Codex developed the alternate construction, formal proofs and tests under the research director's direction. The technical checks were made with separate AI passes. No independent human review or priority is claimed.
