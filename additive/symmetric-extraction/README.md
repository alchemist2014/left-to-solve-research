# A sharp difference threshold for generalized Sidon subsets of symmetric sets

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Formal theorem](lean/SymmetricExtraction.lean#L757) · [Axiom inventory](lean/Receipt.json) · [Release](https://github.com/alchemist2014/left-to-solve-research/releases/tag/symmetric-extraction-v1)

Suppose F is a finite set of integers and F = s − F. Count each positive difference by the number of pairs producing it. Count representations of a sum as unordered pairs, allowing a repeated element. A subset is B₂[g] when every sum has at most g such representations.

**Exact answer.** If every positive difference has at most 2g+1 representations and g ≥ 1, the maximum size of a B₂[g] subset of F is

    min(n, floor(n/2) + g),  n = |F|.

The central sum bounds the size from above. The proof attains this bound by choosing signs from reflected pairs. In the even case, pairs of reflected forbidden supports can prevent fewer additions than the number of omitted points.

This includes the ordinary Sidon case g = 1 at difference cap three. Every ten-element symmetric set at this cap has Sidon number six. At cap four the set {0, 1, 2, 4, 7, 11, 14, 16, 17, 18} has Sidon number five.

**Sharpness for large sets.** At cap 2g+2 the paper constructs, for every sufficiently large n, symmetric n-element sets with largest B₂[g] subset of size o(n). The written proof gives explicit power savings for every fixed g. The optimal exponent in this range is unknown. For g = 1 the examples give an upper estimate of order n^(5/6)(log n)^(1/6), using the sparse random Sidon theorem of Kohayakawa, Lee, Rödl and Samotij.

**Relation to the unrestricted problem.** The exact formula also holds inside any fiber A ∩ (s − A) of a set with the stated difference cap. A fiber may be small. The sharp order for arbitrary parents in [the Sárközy and Sós problem](https://github.com/lefttosolve2/open-math-agents/pull/188979) remains open. The paper credits the earlier [bounded-difference manuscript](https://doi.org/10.5281/zenodo.24765948) and its sources.

## Formal scope and replay

[SymmetricExtraction.optimum](lean/SymmetricExtraction.lean#L757) and [SymmetricExtraction.on_fiber](lean/SymmetricExtraction.lean#L835) give an attained greatest cardinality for all parameters in the exact result. In the source, `starts A d` counts a positive difference, and `half B t` takes the lower endpoint of each unordered pair summing to t. Its cardinality counts the diagonal once. The formalization includes 34 named theorems. Six were in the earlier [reflection file](https://github.com/alchemist2014/left-to-solve-research/tree/1dab1437a59940df5745b98df85e54a6276b031b/additive/bounded-difference-sidon-extraction/lean). The asymptotic estimates, random sample construction and size enumerator in the paper have written proofs.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in that environment, run the following commands.

```sh
python3 -I -B lean/replay.py > Replay.lean
lake env lean Replay.lean
```

The replay utility checks the source and [statement template](lean/AllFrozen.txt) digests and adds 34 axiom queries. Compare the output with the inventory. The compilation must succeed. All reported axioms belong to the standard set of `propext`, `Classical.choice` and `Quot.sound`.

## Computations

The following checks require Linux, bubblewrap and Python 3. The expected output of each diff is empty.

```sh
sh replay.sh | diff - check.json
sh replay.sh --greedy | diff - greedy.json
sh replay.sh --exponents | diff - exponents.json
```

* [Direct subset enumeration](check.py) checked all 72,834 subsets across 786 symmetric parents at cap at most three. It also checked the B₂[2] size histogram on all 859,330 subsets across 2,369 parents at cap at most four.
* [Construction](greedy.py) tests all 12,286 nonempty symmetric sets with minimum zero and maximum at most 24. It checks all 44,668 eligible choices of parent and g through the trivial full-set range. It compares forbidden additions with direct sum counts and makes 20,133 final additions.
* [Rational arithmetic](exponents.py) checks the exponent inequalities and substitutions for 2 ≤ ℓ ≤ 200. These bounded checks are separate from the mathematical proofs.

The author directed the research. OpenAI Codex (GPT-6) produced the mathematics, software, written manuscript and formal proofs, with separate adversarial checks. Peer review and priority are unconfirmed. [License](LICENSE).

## Earlier observation and subsequent result

At difference cap two the reflection fiber is a symmetric Sidon set. [Forey, Fresán and Kowalski, Section 1](https://people.math.ethz.ch/~kowalski/algebraic-sidon-sets.pdf#page=1) already observe that choosing one point from each noncentral pair of such a set yields a Sidon subset. A [subsequent paper](https://doi.org/10.5281/zenodo.25131730) studies the extra constraints from exterior points. In particular, if exactly three points have no partner at a sum and its fiber has f ≥ 5 points, the largest B₂[2] subset of the entire cap-two parent has size floor(f/2)+5. The proof of existence is written and uses a finite calculation in the general case.
