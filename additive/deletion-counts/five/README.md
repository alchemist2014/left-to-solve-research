# Five exterior marks force two other excessive sums

This supplement extends the [three- and four-exterior calculation](https://doi.org/10.5281/zenodo.25133062) without a bound on span. Under the [one-deletion hypotheses](https://doi.org/10.5281/zenodo.25132459), suppose five marks have no partner at the prescribed sum. If one deletion fails, there are exactly two other excessive sums. Consequently b=6, g=5 and there are 17 marks. There are 96 optimal subsets of size 15, including 36 that retain every unpaired mark. This excludes an alternative that would have b=10 and g=7. A classification of every five-exterior shape is still open here.

## Why the two calculations agree

The [primary proof](k5-triples-dec12.md) gives the rank reduction and the test on two rows at a time. That test reduces 45,840,178 later pairs admitting an earlier row in rank order to 778,938. Testing the two remaining pairs leaves 1,853 full systems for rational elimination. The [receipt](k5-triples-dec12.json) includes a witness for each of the last twenty violations.

The [second program](full.cpp) constructs the full graph of all four pairings for every one of the 139,506,577 ordered triples satisfying the rank conditions. It omits the two-row projections. The two programs share the necessary rank reduction, but use different propagation algorithms. In the second program the last two omitted sets are chosen as an unordered pair and oriented by median. The final ordering is unique because a diagonal determines its sum. Each rank is paired by reversal within the corresponding support. This gives the same 15,504 possible exterior placements and 278,665,673 ordered later pairs as the first program.

Work in centered coordinates, and denote the three ordered noncentral medians by a,b,c in this paragraph. They are nonzero with b and c positive. Start at the first median with coordinate form (1,0,0) evaluated at (a,b,c). A reflection replaces a form v by 2e−v, where e is either zero or the unit vector of that median. When a rank is reached twice, the difference of the two forms is a necessary homogeneous relation. In a connected graph two independent relations are guaranteed. Compare the initial loop with each of the other two by propagating along paths. After accounting for the loops, the path relations reduce modulo two to independent vectors, as in Section 2 of the counting paper. The traversal checks all edges, including loops. A disconnected graph is excluded by the [formal connectedness result](https://github.com/alchemist2014/left-to-solve-research/blob/4f41fba47e6dc28e84df974df4c736c140c41f92/additive/deletion-counts/lean/DeletionCounts.lean#L243).

Cross the first two independent relations to obtain the only possible direction of the medians. Reject inconsistent signs, order, or any further relation whose dot product with it is nonzero. Order and each gap multiplicity are invariant under positive rescaling. The remaining tests therefore apply to the entire line. There are at most 21 ranks. Each step changes each signed coefficient by at most two after sign reversal. Forms have absolute coefficients at most 43, relation entries at most 86, cross product entries at most 14,792 and the resulting dot products and coordinate differences are bounded by 3,816,336. The counts use 64-bit integers.

The [full calculation](full.txt) rejects 77,642,611 systems by rank, 61,856,091 by median conditions, 7,763 by coincidences, one by order and 91 by an exterior mark having a mate. Of the last 20 generators, three attain peak difference multiplicity 14, four attain 15, seven attain 16 and six attain 17. This agrees with the rational calculation. All exceed the required bound 10.

## Reproduce

On Linux with Python 3.10 or newer, GNU C++17 and bubblewrap, run the following in this folder. Each program runs in isolation. Exact agreement gives no diff.

~~~sh
sh k5-triples-dec12.sh | diff - k5-triples-dec12.json
sh full.sh | diff - full.txt
~~~

This is a written proof with exhaustive computer assistance. Lean covers the connectedness lemma used here. The rank enumeration and eliminations have no Lean certification. OpenAI Codex (GPT-6) developed the proof and both programs under the research director's direction. Independent human review and priority remain unconfirmed. [License](LICENSE)
