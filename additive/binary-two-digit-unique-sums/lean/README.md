# Three formal lemmas for the binary two-digit proof

These lemmas support two steps of the written proof in version 2. In a simple graph where two disjoint edges always have another perfect matching on their four vertices, nonadjacent nonisolated vertices have the same neighbors. Consequently nonadjacency partitions the nonisolated vertices into the parts of a complete multipartite graph. A separate lemma proves that when each color in a sequence repeats two or three positions later, it occurs in every subsequent window of length three.

The binary carry counts, the remaining color arguments and the sharp example are established in the [manuscript](../paper.tex). The formal file covers only the graph and sequence statements above.

The check used Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. In a matching Mathlib project run the command below from its root, substituting the path to this supplement.

~~~sh
lake env lean /path/to/Matching.lean
~~~

To reproduce the axiom report, append the commands below to a temporary copy and run the same check. The saved output records the three theorem names and their standard Lean axioms.

~~~lean
#print axioms BinaryPairGraph.neighbor_transfer
#print axioms BinaryPairGraph.nonadjacency_equivalence
#print axioms BinaryPairGraph.color_in_every_later_triple
~~~
