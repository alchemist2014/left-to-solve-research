# Stability of three-sum-free subsets in three classical cyclic Sidon constructions

Let T be any affine positive integer lift of a planar Singer, quadratic Bose-Chowla or Ruzsa Sidon set, with modulus v and k marks. A subset that avoids four distinct entries satisfying x+y+z=w and has size (2/3+o(1))k differs from T∩(v/3,v] in o(k) marks. The first two constructions allow every prime power, including characteristics two and three.

The maximum fraction 2/3, the upper-interval example and the two possible limiting distributions came from the earlier publication. This manuscript shows that the constant density 2/3 distribution cannot arise. A group law on the three input parameters forces a hypothetical extremizer's omissions in any interval below v/3 to agree locally with one coset of index three. Character estimates then show that such deletions leave ordinary solutions. The statement concerns the three named constructions. [Earlier extremal theorem and dichotomy](https://doi.org/10.5281/zenodo.24766452)

A uniformly chosen solution-free subset typically contains about k/3 marks: almost none below v/3, and half the available upper marks in each fixed interval. The probability of a deviation by any fixed positive proportion of k decays exponentially. This uses robust stability and the earlier container bound.

The principal directed the research. OpenAI Codex developed the mathematical argument, verification programs and manuscript. Separate AI review tested the arguments. External peer review and formal verification remain outstanding.

## Exact computations

Run these Python 3 commands from this directory. A successful comparison produces no output.

    python3 -B hidden.py | cmp - hidden.json
    python3 -B physical.py | cmp - physical.json
    python3 -B coset_logic.py | cmp - coset_logic.json
    python3 -B toric_hidden.py | cmp - toric_hidden.json

The Ruzsa field checker covers all 942 choices of field constants at six primes from 5 to 19, including split, nonsplit and repeated-root group laws. It compares 2,961,858 input triples and tests 114,420 potential coincidences among points where character cancellation could fail. The second checker counts ordinary solutions directly using four actual lifts at primes 1009, 1013, 2011 and 2027. Every one of the 36 choices of omitted source and output classes retained distinct solutions. The independent coset checker exhausts 276,079 functions and targets in cyclic groups of order 2 through 9 and in C3 × C3. Its 54 zero-defect cases are exactly full index-three cosets for the eligible targets. The toric checker examines 647 reductions of affine translates in the Singer and Bose-Chowla families at q = 2, 3, 4, 5, 7, 8, 9 and 11. It distinguishes 299 split, 242 nonsplit and 106 additive groups. It checks 461,234 group-law and ternary identities, 417,369 modular triples outside exception sets, and 4,895 output branch checks including 548 exceptional rows. These finite results check specific identities and class patterns; the asymptotic theorem uses the written proof.

Build the manuscript from paper.tex and toric.tex with latexmk -pdf paper.tex.
