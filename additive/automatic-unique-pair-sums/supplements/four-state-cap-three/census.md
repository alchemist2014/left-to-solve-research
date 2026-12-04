# Binary automata with at most four states after the first digit

**Finite obstruction.** Suppose an infinite subset A of the nonnegative integers is recognized in base two by a complete deterministic automaton with at most four reachable states after the leading one. Membership of zero is arbitrary. If all sufficiently large integers have at most three unordered representations in A+A, infinitely many have exactly one. This covers any four-state complete binary DFA acting directly on canonical words: the suffix after the first one starts in a reachable DFA state and uses at most those same four states. A partial automaton must count its rejecting sink for this bound. The search gives no assertion for five or more suffix states or for all bases.

## Reduction and enumeration

The existing cap-dependent growth theorem for automatic integer sets bounds the polynomial degree of cumulative canonical word counts by 1+floor(log₂3)=2 at cap three. For an eventual cap remove the finite prefix first and then restore it, which preserves growth degree. Chen and Lv's unrestricted lower bound for sets with finitely many singleton sums excludes degrees below two. Therefore only quadratic growth can support a counterexample. [Automatic growth theorem](https://doi.org/10.5281/zenodo.24779915) · [Chen and Lv, Theorem 1.1](https://arxiv.org/pdf/1711.00186#page=2)

The census fixes initial state 0 after the canonical leading one. States are numbered in breadth-first order of first encounter, reading digit edges 0 then 1; all discovered states must be reachable. Partition refinement removes each presentation whose states are not pairwise distinguishable. A productive strongly connected component with a branching internal transition gives exponential growth (two return loops with different initial edges). Otherwise every productive cyclic component is a single directed cycle, and the maximum number of cyclic components on an accepting path is the degree of cumulative growth. The upper bound follows by recording a finite path skeleton and the nonnegative traversal counts. The lower bound follows by taking all choices with small total length; distinct counts give distinct words on a fixed deterministic skeleton. The empty or finite language has bounded cumulative growth.

| Minimal suffix states | Reachable graphs | Minimal final-state languages | Quadratic suffix languages | Quadratic sets, zero optional | Singleton ray certified | Ray with at least four certified |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 0 | 0 | 0 | 0 |
| 2 | 12 | 24 | 0 | 0 | 0 | 0 |
| 3 | 216 | 1,028 | 8 | 16 | 5 | 11 |
| 4 | 5,248 | 56,014 | 256 | 512 | 318 | 194 |

The last two columns partition the search by its first certified ray. A set could in principle have both kinds of ray.

## Exact certificates

For a positive target s written in binary, represent 0≤a≤b≤s by words padded with leading zeros to its length. The two copies of the suffix DFA have an extra state for that leading padding; a word of all zeros is included exactly when the zero flag is set. From most significant to least significant, track the two states, a carry c out of the current bit, and the Boolean recording that the first summand is already strictly smaller. At target digit d choose summand digits i,j consistent with the order; continue iff the carry into this column, d+2c−i−j, is 0 or 1. Require zero carry on both exterior ends. This enumerates each sorted representation exactly once, including diagonal pairs. Each partial-path count can be truncated at four because all continuation weights are nonnegative integers and truncation commutes with addition. The complete vector evolves deterministically for each target digit.

Every retained presentation includes a certificate (u,v,w,z), with v nonempty, u beginning in 1 and z equal to 1 or 4. The entire count vector after u equals the vector after uv, and reading w gives truncated answer z. Thus all canonical targets with words uv^j w, j≥0, have the asserted multiplicity. Ordinary pair enumeration independently checked the digit calculation for every target 0 through 127 for each of 528 candidate sets, totaling 67,584 comparisons.

The exact *global* cap census found 418 sets with an explicit target of multiplicity at least four, witnessed by marks no greater than 8,191. For each of the other 110 candidates, the checker closed the entire reachable truncated-vector state graph over positive canonical target words (119 through 888 vectors per candidate) and separately tested target zero. Exactly **107** have maximum multiplicity three and **3** have maximum two. Every one has a certified singleton ray. At three suffix states the only quadratic set with global cap three consists of the integers with exactly two binary ones, excluding zero. The certified ray in that example consists of powers of two.

[Exact checker](check.py) · [All 528 presentation-level certificates](results.json). The program completed in a read-only network-isolated sandbox. No earlier low-state DFA census appeared in the project search. This is a bounded classification conditional only on the cited structural growth results. It does not classify Sándor's historical example.
