# Unique representations of products and sums under bounded multiplicity

Suppose an infinite set A of positive integers has bounded unordered pair-product multiplicities and only finitely many uniquely represented products. The manuscript finds an infinite subset of A of the form {m b^j : j∈J}, with m and b positive integers, b≥2. Each of its pair products has the same multiplicity among all pairs from A. The converse construction is exponentiation, so the additive and multiplicative existence questions agree at each fixed cap. The cap-two infinite existence question remains unresolved here.

A second theorem classifies all finite real sets with unordered pair-sum multiplicity at most two and at most seven uniquely represented sums. Table 1 lists all twelve affine classes of size at least four. A three-point arithmetic progression has four singleton sums, and every other triple has six. The sharp maximum size at seven or fewer singleton sums is seven. The subcase of at most five has a hand proof. Taking logarithms gives the corresponding list of finite positive-integer product sets.

The principal directed the research. OpenAI Codex (GPT-6) developed the arguments, code and manuscript; separate AI agents reviewed the proofs and performed independent finite audits. The geometric theorem uses an infinitary proof. The seven-singleton theorem combines an exhaustive rational chamber argument and exact enumeration. Neither result has undergone external peer review or Lean formalization.

Sándor's cap-three example already answers the unrestricted product question of Sárközy and Sós by exponentiation. The manuscript credits this deduction and the earlier greedy recurrence of Kuca. [Sándor](https://doi.org/10.1023/A:1015261010544) · [Sárközy and Sós, Problem 7.6](https://doi.org/10.1007/978-3-642-60408-9_11) · [Sárközy, Problem 1](https://doi.org/10.1007/978-3-540-32439-3_15) · [Kuca](https://arxiv.org/abs/1804.09594)

## Reproduction

Run from this directory using Python 3 and a C++20 compiler. Each comparison exits successfully when the fresh result matches the saved data.

    python3 -B edge_layers.py | cmp - edge_layers.json
    python3 -B five.py | cmp - five.json
    python3 -B classify.py | cmp - classify.json
    c++ -std=c++20 -O2 independent.cpp -o /tmp/few-unique-sumsets
    /tmp/few-unique-sumsets 40 | cmp - diameter40.csv
    python3 -B check_types.py | cmp - check_types.json

The lattice checks enumerate every one of the 4,095 nonempty subsets of a 3-by-4 rectangle. They test local descent, bounded-step and extremal-pair alternatives. The five-singleton checker visits all 131,072 subsets of {0,…,16}. The real-set classifier visits 60,808 endpoint samples across 505 slopes, accounting for open intervals, special rational slopes, nonintegral endpoint coincidences and empty tails. The C++ census independently visits 1,904,420 increasing-set prefixes through diameter 40. The final checker supplies twelve nonzero determinants proving that the equal-sum relations of the table's patterns determine their affine classes. It also reconciles their exact counts against all 968 qualifying nonempty integer sets with minimum zero and maximum at most 40.

Build the manuscript with `latexmk -pdf paper.tex`.
