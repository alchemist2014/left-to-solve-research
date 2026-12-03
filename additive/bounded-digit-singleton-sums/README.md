# Unique pair sums in bounded sumsets of smooth numbers

Fix a finite list of primes and an integer d. Suppose every member of an infinite set A of nonnegative integers can be written as a sum of at most d positive integers having no prime factors outside that list. If every sufficiently large integer has at most two unordered representations as a sum of two members of A, infinitely many integers have exactly one. Repetition is allowed in each pair.

Version 2 strengthens the conclusion. There is an infinite subset C of A such that for each two distinct c,c′ in C the only unordered pair in the entire set A with sum c+c′ is {c,c′}. The theorem counts repeated summands among potential alternatives. The examples in the paper explain why one cannot require this for diagonal sums or insist that C lie in any preassigned infinite subset.

The paper also gives an elementary proof for every fixed digit-sum bound in every integer base. A counterexample to Sárközy’s unrestricted cap-two question would have unbounded digit sum in every base and unbounded additive length over every finite set of primes. A bound on digit sum in a common base is sufficient but unnecessary for applying the smooth-number argument.

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Sárközy’s original question](https://doi.org/10.1007/978-3-540-32439-3_15)

## Proof and prior work

The argument uses Ramsey's theorem to extract repeated digit or factor patterns. A fixed target keeps all of its representations in that description. The cap excludes summands occupying three independent slots. Parity at four slots makes the two-slot patterns symmetric. Swapping two equal slots in a three-slot target leaves exactly one unordered representation fixed, so the total count is odd. Under the cap it must be one.

Erdős, and later Nešetřil and Serra, previously used separated digit positions, Ramsey's theorem and complementary choices in additive representation problems. Győry, Hajdu and Sárközy previously considered the same ambient smooth sumsets. The smooth-number transfer uses the classical nondegenerate unit-equation theorem. The special case of smooth numbers themselves follows directly from that theorem. The paper identifies the results used and the prior three-binary-digit result in its references.

## Reproduction

The six programs below use the Python standard library. Run in this directory.

```sh
python3 -I -B slot_check.py | cmp - slot_check.json
python3 -I -B radix_check.py | cmp - radix_check.json
python3 -I -B independent_radix.py | cmp - independent_radix.json
python3 -I -B smooth_check.py | cmp - smooth_check.json
python3 -I -B independent_smooth.py | cmp - independent_smooth.json
python3 -I -B clique_check.py | cmp - clique_check.json
```

The slot checker enumerates 4,608 ordered coefficient matrices and 256 models for the lower arities. The radix checker compares direct unordered integer addition with reversed carries for 12,558 target and digit-bound choices in bases 2 through 6. It also tests widely separated targets with two moving centers in each of three slots. The independent radix checker enumerates literal integer decompositions in six bases. The smooth-number checker distinguishes actual pairs of integers from potentially numerous token expressions. Its finite examples include small ratios that are exceptions to separation. The second smooth-number program examines 28 targets, including near-equal centers and fractional target coordinates. It distinguishes 579 actual pairs of summands from 1,555 token expansions. The proof of eventual separation uses the cited Diophantine theorem.

The new checker tests the cap directly on 4,608 ordered coefficient tables and checks 1,536 pairs in symmetric finite models. The [Lean source](FourSlots.lean) verifies the implications of the four-slot parity identities and their coefficient-level form over formal power series. The [Lean receipt](lean-receipt.json) gives the pinned mathlib commit and axioms. In that toolchain, use `lake env lean FourSlots.lean` to replay the three declarations. The infinite theorem has a written proof and independent internal reviews. External mathematical review is pending. OpenAI Codex developed the mathematics and checkers under the research director's direction. Run pdflatex twice on paper.tex to rebuild the manuscript.
