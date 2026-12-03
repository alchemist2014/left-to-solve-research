# Classical affine lifts without a solution of x+y+z=w

The census computes the largest subset in two conventions, first forbidding all solutions and then forbidding solutions with four pairwise distinct entries. All variables are ordinary positive integers. The table covers every translation and unit dilation at each listed field order up to 11. Larger orders use the fixed sample in the C++ program.

Each row of maxima.txt gives the family, field order, modulus, number of marks k, number of affine lifts, smallest size of the high interval among those lifts, minimum and maximum optima with repetitions allowed, and the corresponding two optima for the distinct-entry convention. The next k+1 entries count the lifts by their optimum from 0 through k for the first convention. The final k+1 entries do the same for the second convention. The cut using all marks strictly above v/3 supplies a valid lower bound in every case.

The field constructions are frozen in parents.txt. Regenerate them with parents.py in the research tree. The table can be reproduced directly from that data.

```sh
c++ -std=c++20 -O2 maximum.cpp -o /tmp/classical-three-one-maximum
/tmp/classical-three-one-maximum < parents.txt > /tmp/classical-three-one-maxima.txt
cmp /tmp/classical-three-one-maxima.txt maxima.txt
python3 verify.py
```

The C++ search branches on a forbidden edge that remains present. Every admissible subset must drop one of its vertices. The separate Python program enumerates all subsets directly through field order five and compares the complete optimum histograms. These finite optima do not imply an asymptotic upper bound.
