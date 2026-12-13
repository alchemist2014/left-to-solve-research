# Exact cyclic kernel checks

Run `sh replay.sh` on Linux with Bubblewrap, GNU cmp and Python 3.9 or
later. The script uses read-only sources, no network and exact integer or
rational arithmetic. A fresh run must reproduce `results.json` byte for
byte. Use `sh replay.sh --print` to display the tables.

## What is checked

Write N = P^R and let S be a set of nonzero frequencies modulo N.
A probability law μ with transform zero on S gives r independent
dilates by 1,P,...,P^(r−1). Their sum has Fourier transform equal
to the product of the dilated transforms. If h frequencies escape
all r preimages of S, Fourier inversion gives

    μ(0)^r ≤ Pr(sum of dilates = 0) ≤ h/N.

Translation gives the same atom bound at every point. For each test
the program checks the inequalities on an optimizing law and verifies
a matching nonnegative kernel K of mean one, with K(0)μ(0) = 1 and
spectrum in {0} ∪ S. In particular K(0)^r h ≥ N. Since every admissible
law integrates K to one, the feasible pair certifies both optima. The
point-coordinate convolution is also checked directly for phase masks
on groups of order at most 216.

## Offset masks

For each prime t dividing P write a_t = v_t(P). Use nonnegative offsets
b_t and select a frequency if every integer lift n has

    min_t floor((v_t(n)+b_t)/a_t) ≡ 0 mod r.

The zero class is excluded. For any other class at least one valuation
is below a_t R and hence fixed. A valuation at the cutoff can be lifted
to any larger value by the Chinese remainder theorem. The least fixed
level caps the possible minimum. The program checks every resulting
combination of truncated levels against a subgroup construction. The
cutoff matters. For P = 6, R = r = 2 and offsets (2,0), the two lifts
18 and 54 have minima 2 and 3. Their class cannot be selected.

Let g_i be the product of t^min(a_t R,max(0,a_t i−b_t)) over t dividing
P. The frequency subgroup H_i consists of multiples of g_i modulo N.
Use the layers H_i minus H_{i+1} for i a nonnegative multiple of r
through R + min_t floor(b_t/a_t). These layers give the forced set S.
Indeed through that cutoff the lower threshold at i is testable on
the residue, and membership in H_{i+1} means some lift can meet the
next threshold. Above the cutoff at least one threshold cannot be
forced. The possible minimum levels of a nonzero residue form an
integer interval, so all lifts select it only at a single forced level.

Let B_i be the subgroup of order g_i in the point group and let
d_i = g_{i+1}/g_i. Form the product over selected layers of

    1 + d_i 1_{B_i} − 1_{B_{i+1}}.

Each factor has mean one, is nonnegative and has its nonconstant
spectrum in the corresponding layer. A sum of nonzero frequencies
from distinct layers stays in the layer of least index. The product
therefore has mean one, permitted spectrum and peak ∏d_i. For a matching
law take the independent sum of uniform representatives of B_{i+1}
modulo B_i for the selected layers. The program enumerates these sums,
checks distinctness and symmetrizes under multiplication by units.

The offset tests use P in {6,10,12} with R from 2 through 4 and P = 30
with R from 2 through 3. For each, r is 2 or 3 and b_t independently
ranges from 0 through a_t+1. All 288 pairs pass. In 284 tests h < N,
and 22 attain the convolution bound. The program checks h ≤ P^(C+r−1)
for C = max_t ceil(b_t/a_t). With no offsets the peak is P^ceil(R/r).

## Exact primal and dual recovery

Every test set is a union of multiplicative unit orbits. Write E for
the divisors of N, which index the orbits by additive order. The order
1 point is zero. Let c_d(x) be the Ramanujan sum over the primitive
characters of order d. The code computes it by Möbius inversion. With
orbit masses z_e the primal maximizes z₁ under z_e ≥ 0 and

    Σ z_e = 1,    Σ c_d(N/e) z_e = 0  for each selected order d.

The routine `optimum` uses rational simplex pivots. A single artificial
column supplies the normalization, with objective coefficient −1.
Uniform masses give a positive feasible objective without this variable,
so any optimum has the artificial variable zero. The final basis gives
dual multipliers y_d including y₁ for normalization. The recovered
kernel at points of order e is Σ y_d c_d(N/e) divided by y₁. The
program checks both witnesses directly, including the spectrum via
the transpose transform. No optimality claim depends on simplex
termination or numerical tolerances.

For 14 phase masks let the individual levels be floor(v_t/a_t).
Select the minimum level modulo r equal to one when all levels agree,
zero otherwise. On the full valuation lattice extend the indicator by
zero outside the nonnegative orthant. For each coordinate ranging from
−r a_t through R a_t, the code checks that its r-shift window sum
depends only on the negative parts and equals one in the orthant.
Use P in {6,10,12} at R = 2,3 and P = 30 at R = 2, always r = 2,3.
The complete pair for P = 6, R = 3, r = 2 is recorded. It has h = 3,
peak 18 and a kernel value 9/2 on the points of order 36.

Finally, take every subset of the eight nontrivial orders modulo 36
and test both r = 2,3 with P = 6. These 512 checks include 362 cases
of overlapping preimages and 48 with nonintegral optimal peak.
The JSON contains a complete overlap example. These extra masks test
the kernel argument without assuming an underlying valuation law.

The checks cover finite cyclic groups and specified masks. They do
not verify the extraction of Fourier zeros from an analytic law or an
asymptotic limit.
