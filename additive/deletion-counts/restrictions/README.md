# A cap restriction and unequal gaps in four-sum obstructions

Section 8 of the [manuscript](../paper.pdf) proves two necessary conditions for a failure with four excessive sums including the designated sum. At even k the difference cap must be 2k−1, at odd k it must be 2k, and the three other sums cannot be in arithmetic progression. The [existence question](https://github.com/lefttosolve2/open-math-agents/pull/274248) remains open here.

[The structural reduction](https://doi.org/10.5281/zenodo.25132459) uses supports of unordered pair sums, with a diagonal counted once. The [version 2 parity argument](https://doi.org/10.5281/zenodo.25133544) rules out a common omission. After dividing out the gcd of differences, reflecting if needed, centering and translating the minimum back to zero, the central sum is n=2R and the other sums are n+q−c, n+q and n+q+d. The integer n is odd, as is q. The gaps c,d are even and positive.

## Lean and the written reduction

* [SingleOmission.single_impossible](SingleOmission.lean#L294) excludes a single double omission. When b=2k+1, the three noncentral omissions have total size 3k+3 and cover 3k+2 core points. Only zero misses two rows. Its partners include n and n+q−c. The other marks use at least two noncentral rows and the exterior marks use all three. The file treats all three sign cases. The inner mixed case ends with the three diagonal marks, without an enumeration. [Frozen statements](SingleOmission.txt) · [Axiom reports](SingleOmission.json)
* [ArithmeticRows.ap_impossible](ArithmeticRows.lean#L103) treats c=d. Each positive mark uses at least one of the two larger noncentral labels. At most one mark can miss both outer labels. The two outer supports have equal cardinality. The hypothesis q<n follows because the class of n has at least two core points, its maximum is n, and its minimum is at least q. The file derives the endpoint conditions, constructs an injection between supports with one endpoint removed, proves surjectivity from equal size, and computes the contradictory sum parity. [Frozen statements](ArithmeticRows.txt) · [Axiom reports](ArithmeticRows.json)

Each file assumes explicit local consequences of the original problem. In particular a pair at gap d forces its anchor at the middle label, and a difference equal to a noncentral label offset forces the corresponding central partner. Both rules follow by saturation as in Section 7. The formalizations cover the contradictions from the listed hypotheses. The preceding deductions from the original multiplicity conditions are written proofs.

For an independent replay in an isolated Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, use the following from a copy of this folder in the project.

~~~sh
python3 -I replay.py > SingleReplay.lean
lake env lean SingleReplay.lean
python3 -I replay_ap.py > ProgressionReplay.lean
lake env lean ProgressionReplay.lean
~~~

## Independent finite checks

The checkers enumerate subsets in [0,n+max(p,0)] containing 0, n, n+p and the three diagonal marks. A mark above n is exterior, so its required p-partner gives this upper bound. In both checks p=q−c, r=q+d and the labels p<q<r run over nonopposite odd integers in [−11,11] with q>0.

* [Single double omission](check.py) takes odd n from 9 through 19, b=2k+1, even k≥2 and cardinality 4k+2. Of 816,414 examples tried, 384 meet the four support sizes. None has the required degrees. [Exact output](check.json)
* [Arithmetic progression](ap.py) takes odd n from 1 through 19, p+r=2q, 2≤k≤6 and b in {2k−1,2k,2k+1} with b+k odd. Of 1,574,304 examples tried, 1,500 meet the support sizes. None has the union of the three noncentral omissions equal to the core. [Exact output](ap.json)

The ranges can overlap. Neither count is used as the proof. The [main reproduction script](../replay.sh) checks both outputs in isolation.

OpenAI Codex carried out the mathematics and programming under the research director's direction. Independent human review and priority are unconfirmed.
