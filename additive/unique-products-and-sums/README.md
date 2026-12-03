# Unique representations of products and sums under bounded multiplicity

Version 2 extends the pair-product edge theorem in the original paper. Given a finite unordered h-product cap and finitely many unique h-products at one fixed order h≥2, one can find infinitely many members lying on a common integral geometric progression. For products of those members, this subset preserves the original representation counts at every order t≥1 simultaneously. The corresponding additive and multiplicative existence questions agree for each fixed h and cap. This does not assume the singleton condition at every order. [Version 1](https://doi.org/10.5281/zenodo.24766786)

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

Build the manuscript with `latexmk -pdf paper.tex`.
