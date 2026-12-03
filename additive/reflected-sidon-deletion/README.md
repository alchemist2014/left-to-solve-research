# Largest subsets avoiding Lx+y+z=w in three classical cyclic Sidon constructions

Fix a positive integer L. In every affine positive integer lift T of a planar Singer, quadratic Bose-Chowla or Ruzsa cyclic Sidon set, the maximum fraction of marks one can retain while avoiding Lx+y+z=w tends to (L+1)/(L+2) as the field grows. The formula also holds when only solutions with four distinct entries are forbidden. Retaining all marks strictly above v/(L+2), where v is the cyclic modulus, attains the limit.

For L greater than one, an asymptotically extremal subset differs from that upper interval in o(|T|) marks. At L=1 the necessary limiting alternatives are the upper interval and constant density 2/3. Realization of the constant profile is unresolved. As a consequence, for the exact reflected construction in the fixed integer interval [−v,v], the largest admissible reflected set from any one parent has size (4/3+o(1))|T|. The result addresses this restricted construction in [Erdős problem 864](https://www.erdosproblems.com/864).

Under either repetition convention, the number of solution-free subsets is 2^(((L+1)/(L+2)+o(1))|T|). This follows from supersaturation and the hypergraph container theorem of Saxton and Thomason.

The proof tests independent bounded weights at the distinguished input and a second slot, using rational character sums and two degree-two covers. It turns this count into an inequality for the cumulative distribution of a retained subset. The principal directed the investigation. OpenAI Codex performed the mathematical reasoning, programming and drafting, with separate AI review. The proofs have not undergone external peer review or formalization. [Earlier weighted full-parent count](https://doi.org/10.5281/zenodo.24766075)

## Reproduce

Run from this directory, with Python 3 and a C++20 compiler. A zero exit from each comparison verifies the saved output.

    python3 -B two_input.py | cmp - two_input.json
    python3 -B input_output.py | cmp - input_output.json
    python3 -B mixed_rows.py | cmp - mixed_rows.json
    c++ -std=c++20 -O2 finite-maxima/maximum.cpp -o /tmp/classical-three-one-maximum
    python3 -B finite-maxima/replay.py /tmp/classical-three-one-maximum

The finite maxima table uses 44,900 affine parameter pairs at each L in {1,2,3,4,5,8}, or 269,400 parameter and weight combinations. Both repetition conventions were computed separately. All translations and unit dilations were used in the listed fields through order 11, with selected larger orders through 23. Direct enumeration in a second language covered all 1,902 lifts at orders through five and 488,208 subsets across the six weights.

`two_input.py` checks exceptional Ruzsa rows and pole multiplicities in 15,930 field and coefficient kernels, at 8,974,666 ordered pairs of regular rows. The nine field primes range from 5 through 31. The input-output checker tests 1,147,340 quadratic fibers and 826,268 Hasse bounds for smooth fiber products at six primes through 19. Both use L from one through five below the field prime. The toric checker covers 695 affine-image and weight pairs with L from one through five and q in {2,3,4,5,7,8,9,11}, including inseparable powers of the distinguished input. It tests 29,870 physical row coefficients and 9,469 Hasse bounds.

Build the manuscript from this directory with latexmk -pdf paper.tex. The source package includes paper.tex, toric.tex and counting.tex.
