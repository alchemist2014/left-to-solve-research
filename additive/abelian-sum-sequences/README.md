# Uniform pair sums of multisets on finite abelian groups

A sum sequence is a list whose index pairs give every group element the same number of times as a sum. The strict convention counts distinct indices. The augmented convention also counts an index paired with itself. The manuscript classifies both conventions for every finite abelian group. It follows the finite abelian direction proposed by Chung, Folkman and Graham after their cyclic classification. [Manuscript](paper.pdf) · [Original cyclic classification](https://doi.org/10.1016/j.jcta.2018.03.017)

For odd-order groups the multiplicities are constant, with at most one exceptional occurrence added in the strict convention or removed in the augmented convention. For a 2-group the strict solutions form explicit polynomial families in a single integer parameter. At each admissible odd length, all solutions are translates of one profile.

For sets of size at least two under the strict convention, the list has three forms. It includes the whole of an odd-order group. In a mixed group, write n for the order of its Sylow 2-subgroup and h for the odd part. The Sylow 2-subgroup must be elementary abelian. At h=n−1 the set omits one coset of the odd part. At h=n+1 it omits one such coset except for one element. Exactly one representation per group element occurs on C₃ and C₆.

## Reproduction

The Python checkers require Python 3.9 or later and use the standard library. The C++ subset checker requires a C++17 compiler. From this directory run

```sh
python3 -I -B two_primary.py | cmp - two_primary.json
python3 -I -B independent.py | cmp - independent.json
python3 -I -B set_cases.py | cmp - set_cases.json
c++ -O2 -std=c++17 no_repeats.cpp -o /tmp/abelian-no-repeats
/tmp/abelian-no-repeats | cmp - no_repeats.txt
```

- The first Python checker compares 151,380 bounded multiplicity vectors with the phase formulas on six 2-groups. It also generates families at larger parameters and checks their pair counts directly.
- The independent Python program enumerates all multisets through the recorded length bounds on eight groups, including two groups of mixed order. It compares 558 odd-length vectors with the translated canonical profiles.
- For sets, the Python program tests 250,372 pairs of an admissible subset and a counting convention across all 30 abelian group types of orders 2 through 20. It also checks the explicit constructions on three groups of orders 56 and 72.
- The C++ checker covers all 43 abelian group types of orders 1 through 27 for strict pairs. Over 4,257,550 partial states it recovers all 47 labeled solutions of size at least two within that range.

The TeX source can be compiled by running pdflatex twice. The results have written proofs and exact finite checks. The author directed the project. OpenAI Codex (GPT-6) developed the mathematical arguments, wrote the programs and drafted the manuscript. The work awaits external peer review.
