# Finite checks for the Fourier support argument

Run `sh replay.sh` on Linux with Bubblewrap, Python 3.9 or later and GNU
`cmp`. The network-isolated runner compares a fresh calculation with
`results.json` byte for byte. Use `sh replay.sh --print` for the JSON.
All calculations use integers.

**Six cells.** The checker evaluates each vector of six weights from
0 through 6 at a primitive sixth root by reduction modulo z²−z+1.
Of 117,649 vectors, 1,225 vanish, including the zero vector. Removing
opposite pairs from each leaves equal weights on one of the two triples
or the zero vector. If cell 5 is empty, the alternating sum is three
times the weight on cell 2. If cells 4 and 5 are empty, only pairs
remain. These are scalar tests of the measure identities.

**Zero orders.** For each digit count m from 2 through 729, and separately
for the interval factor, the sample set consists of n = b·2^i·3^j with
0 ≤ i ≤ 9 and 0 ≤ j ≤ 8. The bases b are all positive integers at most
18 coprime to 6 and also m with all factors 2 and 3 removed. The code
solves the recurrence

    q(n) + q(n/2) + q(n/3) + q(n/6) = h(n)

with nonintegral arguments assigned zero. The interval has h(n) = 1.
The digit factor has h(n) = 0 on multiples of m and 1 elsewhere. The
answer is compared with e(n)−e(n/m) for digits and e(n) for the interval,
where e is one for integers with both valuations even and zero otherwise.
A negative formal order is an obstruction, since an actual zero cannot
have negative multiplicity. This occurred at n=m for 363 choices of m.
The checker also tests the required odd-frequency samples after adding
the Bernoulli factor for m not a power of three.

**Powers of nine.** For one through four base-nine positions, let B use
digits 0,1,2. Every integer from zero through 9^s−1 occurs exactly once
as a+3b with a,b in B. Only zero belongs to both B and 3B.

The finite checks do not establish the infinite recurrence, the cosine
inequality, or the assertions about compactly supported measures.
