# Unique representations of products and sums under bounded multiplicity

The first two versions establish the pair-product and higher-order edge theorems. Given a finite unordered h-product cap and finitely many unique h-products at one fixed order h≥2, one can find infinitely many members lying on a common integral geometric progression. For products of those members, this subset preserves the original representation counts at every order t≥1 simultaneously. The corresponding additive and multiplicative existence questions agree for each fixed h and cap. This does not assume the singleton condition at every order. [Version 1](https://doi.org/10.5281/zenodo.24766786) · [Version 2](https://doi.org/10.5281/zenodo.24767524)

Version 3 proves a sharp local bound and two conditional results on the structure of sets with few singleton sums.

- If an infinite subset of a nonnegative integer lattice has affine dimension d and at most two unordered representations per pair sum, its number K of singleton sums is at least 5d+1. This holds for the normalized real Freiman dimension of an infinite integer set bounded below as well. If K≤10, every real-valued map preserving pair-sum equalities must be affine in the original coordinate. The corresponding finite-prime valuation bound puts an entire positive-integer product set on one geometric progression if K≤10.
- After translating the minimum to zero and normalizing the smallest positive singleton sum to one, every fixed rational upper bound R on the largest singleton label gives a computable finite list of possible supports for infinite sets with K≤10. A candidate may still fail its forced recurrence or give only a finite set. The finite-cardinality bound for r positive labels is binomial(floor(R/2)+r,r), regardless of the cap.
- In a locally finite, bounded-below real set of unordered pair-sum multiplicity at most two, translate the minimum to zero and let a be the least positive mark. Some singleton sum lies in [2a,9a]. This holds for finite and infinite sets with at least two marks. The finite cores {0,1} and {0,1,2,3,5,7} achieve the two endpoints. Adjoining positive powers of 32 keeps both examples sharp and makes them infinite. For positive integers with pair-product cap two and two least members M<N, the corresponding interval for a unique product is [N²,N⁹/M⁷].

These results use the six-singleton lower bound from version 2. The 1991 arbitrary-cap additive question is due to Erdős and Freud, §4.3.3.I, p. 33. The cap-three counterexample is Sándor's and the explicit remaining question at cap two is Sárközy's. [Original additive conjecture](https://real-j.mtak.hu/9391/1/MTA_MatematikaiLapok_1991.pdf#page=89)

An infinite set of reals with an attained isolated minimum and unordered pair-sum cap two has at least six distinct uniquely represented sums. The same lower bound holds for pair products of positive integers. Two exact computations cover supports of size at most four. Four possible structures of the short relations cover supports of size five. Whether every infinite integer set at cap two has infinitely many singleton values remains open.

The finite classification retained from version 1 describes all finite real sets with unordered pair-sum multiplicity at most two and at most seven uniquely represented sums. Table 1 lists all twelve affine classes of size at least four. A three-point arithmetic progression has four singleton sums, and every other triple has six. The sharp maximum size at seven or fewer singleton sums is seven. The subcase of at most five has a hand proof. Taking logarithms gives the corresponding list of finite positive-integer product sets.

The principal directed the research. OpenAI Codex (GPT-6) developed the arguments, code and manuscript; separate AI agents reviewed the proofs and performed independent finite audits. The geometric theorem uses an infinitary proof. The new lower bound for infinite sets uses a short-relation argument and a finite parameter enumeration. The seven-singleton theorem combines an exhaustive rational chamber argument and exact enumeration. These results have not undergone external peer review or Lean formalization.

Sándor's cap-three example already answers the unrestricted product question of Sárközy and Sós by exponentiation. The manuscript credits this deduction and the earlier greedy recurrence of Kuca. [Sándor](https://doi.org/10.1023/A:1015261010544) · [Sárközy and Sós, Problem 7.6](https://doi.org/10.1007/978-3-642-60408-9_11) · [Sárközy, Problem 1](https://doi.org/10.1007/978-3-540-32439-3_15) · [Kuca](https://arxiv.org/abs/1804.09594)

## Reproduction

Run from this directory using Python 3 and a C++20 compiler. Each comparison exits successfully when the fresh result matches the saved data.

    python3 -B edge_layers.py | cmp - edge_layers.json
    python3 -B five.py | cmp - five.json
    python3 -B classify.py | cmp - classify.json
    c++ -std=c++20 -O2 independent.cpp -o /tmp/few-unique-sumsets
    /tmp/few-unique-sumsets 40 | cmp - diameter40.csv
    python3 -B check_types.py | cmp - check_types.json

    python3 -B higher_layers.py | cmp - higher_layers.json
    python3 -B higher_products.py | cmp - higher_products.json
    python3 -B four_labels.py | cmp - four_labels.json
    c++ -std=c++20 -O2 four_grid.cpp -o /tmp/four-singleton-grid
    /tmp/four-singleton-grid | cmp - four_grid.txt

The higher-order lattice test examines all 511 nonempty subsets of a 3-by-3 grid at h=2,3,4. The independent direct-product test checks 2,635,520 multisets from subsets of {1,...,12} at orders two through five and 223,228 exact face multiplicities. The formula-based four-singleton calculation generates 31,610 primitive candidate triples, of which two terminate with a finite solution. The independent grid covers 114,496,200 integer triples. Of these, 202,230 primitive triples satisfy all three necessary short relations. It obtains precisely the same two outcomes, corresponding to mark sets {0,1,2} and {0,1,2,3} after translation and scaling. The differing last inconsistency values (570 and 1,178) reflect their different candidate ranges.

The lattice checks enumerate every one of the 4,095 nonempty subsets of a 3-by-4 rectangle. They test local descent, bounded-step and extremal-pair alternatives. The five-singleton checker visits all 131,072 subsets of {0,…,16}. The real-set classifier visits 60,808 endpoint samples across 505 slopes, accounting for open intervals, special rational slopes, nonintegral endpoint coincidences and empty tails. The C++ census independently visits 1,904,420 increasing-set prefixes through diameter 40. The final checker supplies twelve nonzero determinants proving that the equal-sum relations of the table's patterns determine their affine classes. It also reconciles their exact counts against all 968 qualifying nonempty integer sets with minimum zero and maximum at most 40.

For the five-singleton obstruction, the files below test the possible closed classes of short relations. The pair checkers count designated classes, so one set of labels can occur in more than one case. Each program either returns a finite mark set, finds an explicit impossible representation count, or raises an error. The stored completed runs had no undecided branch.

    c++ -std=c++17 -O3 two_sinks.cpp -o /tmp/unique-two-sinks
    /tmp/unique-two-sinks | cmp - two_sinks.txt
    c++ -std=c++17 -O3 one_pair_sink.cpp -o /tmp/unique-one-pair
    /tmp/unique-one-pair | cmp - one_pair_sink.txt
    c++ -std=c++17 -O3 three_sink.cpp -o /tmp/unique-three-sink
    /tmp/unique-three-sink | cmp - three_sink.txt
    python3 -B sink_witnesses.py | cmp - sink_witnesses.json
    c++ -std=c++20 -O3 four_box.cpp -o /tmp/unique-four-box
    python3 -B replay_four_box.py /tmp/unique-four-box
    c++ -std=c++20 -O3 four_conflicts.cpp -o /tmp/unique-four-conflicts
    python3 -B replay_four_box.py /tmp/unique-four-conflicts conflicts

The first three enumerations reconstruct 222,856, 1,750,797 and 6,377,189 candidates, respectively. At primitive height 729, one checker uses short relations to select 619,956,941 candidates. An independent checker selects 93,602,083 candidates from conflicts among previously forced marks. Both return the same four primitive oriented sets. The only finite results up to reflection, translation and scaling have marks {0,1,2,3,5} or {0,1,2,3,5,7} when there are exactly five singleton sums.

Version 3 exact checks can be replayed from the same directory.

    python3 -B rank_faces.py | cmp - rank_faces.json
    python3 -B rank_edges.py | cmp - rank_edges.json
    python3 -B freiman_model.py | cmp - freiman_model.json
    python3 -B ratio_candidates.py | cmp - ratio_candidates.json
    python3 -B scale_bands.py | cmp - scale_bands.json
    python3 -B scale_projection.py | cmp - scale_projection.json
    python3 -B scale_projection_independent.py | cmp - scale_projection_independent.json
    python3 -B scale_window.py | cmp - scale_window.json
    python3 -B scale_chambers.py | cmp - scale_chambers.json

The face checker compared 13,528 finite face/order instances. The edge checker examined separated and shared ray anchors in two truncated lattice models. The Freiman checker tested all 2,048 sets in {0,...,11} containing zero and a separate ten-mark example with genuine order-two torsion. The parameter tree examples have eight and seven leaves, respectively. To request a list for other rational bounds, run `python3 -B ratio_candidates.py --max-singletons K --ratio R` with numerical values. The proof gives termination for K≤10. The demo replays alone give no complexity bound. The smaller global-support calculation excludes 1,176 rational cases across 12 families. For the local interval theorem there are 18 families. The degree-first verifier settles 1,862 rational exceptional scales. An independent operand-based proof requires 37 family/scale checks, including 22 in the 12-family subcase. A third independent checker verifies every ordering by processing 2,125 single parameter values and 2,143 intervening open intervals, including the unbounded intervals.

Build the manuscript with `latexmk -pdf paper.tex`.
