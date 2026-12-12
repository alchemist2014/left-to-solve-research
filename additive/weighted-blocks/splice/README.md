# A duplicated count in a finite profile

For an integer shift list e of length h and any nonnegative integer function k, suppose the profile M(t) is the sum of k(t+e_i) over the list. If M has finite support and h is positive, then k has finite support. Each translated summand is bounded by M. Summation over all integer t gives total mass h times the mass of k. Repeated shifts and negative shifts are permitted.

Suppose N agrees with M through an integer p and equals M(t−1) for t>p. Its support is automatically finite. Its total mass is the mass of M plus M(p). One way to sum without subtraction is to put F(t)=M(t) on t≥p and zero elsewhere. Then

    N(t)+F(t) = M(t) + M(p) 1_{t=p} + F(t−1).

The theorem `Splice.splice_divides` proves that if N also has a sum representation with h translates, the duplicated value M(p) must be divisible by h. The second list of shifts may be different. The corollary `Splice.no_unit_splice` rules out a duplicated unit at zero when h≥2 and both shift lists agree.

This supplement verifies the discrete arithmetic implication. The derivation of these profiles from an analytic or combinatorial model is outside its scope.

`Splice.txt` contains the declarations frozen before proof development. `Splice.lean` contains all eight proofs. The JSON receipt records the exact Lean version, Mathlib revision, file hashes and axiom queries. Run `python3 replay_lean.py` to verify the digests and emit the complete source with its axiom queries for an independent Lean check.
