# Exact marked binary blocks at shift ten, ranks nine and ten

Put `N = 2^n + 10 = 2M`. Designate `h = n - 2` coins whose projections modulo the odd number `M` are the positive powers `1, 2, ..., 2^(h-1)`. For each designated position its parity chooses one of the two physical lifts. The other two coins are unordered, individually folded by sign to distinct values in `1,...,M-1`. Exactness means that all `2^n` subset sums are distinct modulo `N`. Folding external signs preserves exactness. These are counts of configurations with a designated and oriented block. Changing the designation can change the configuration counted.

| Rank | Marked length | Lift masks | Candidate configurations | Exact | With at least two odd coins | Missing four marked evens | Missing an even physical run of four |
|---|---:|---:|---:|---:|---:|---:|---:|
| 9 | 7 | 128 | 4,309,760 | 445 | 27 | 4 | 0 |
| 10 | 8 | 256 | 34,014,720 | 832 | 27 | 0 | 0 |

At rank nine only one of the four marked failures has at least two odd coins. Its designated block modulo 522 is `1,2,265,269,16,32,64`, and the external pair is `8,128`. The 512 subset sums are distinct. The block has at most three consecutive even positions, while the full system contains the five-term even run `8,16,32,64,128`. All four marked failures, with their maximum lengths, appear in the results file. At rank ten seven configurations have longest marked run exactly four. The shortest physical run among all survivors has length five at rank nine and six at rank ten.

The physical maximum is computed over every unit `u` modulo `M`, using signed classes `[2u],[4u],...` modulo `2M`, stopping at the first missing or repeated class. Its definition is equivalent to taking all units modulo `2M` because a unit modulo the odd number `M` has a unique odd lift.

## Two searches

The first program forms the set `D` of all differences between the sums of marked subsets. Those marked sums are distinct because their reductions modulo `M` are the distinct ordinary integers from 0 through `2^h-1`. For each exterior pair `a<b`, the completed set is exact precisely when none of `a,b,b-a,a+b` belongs to `D` modulo `N`. These are all differences, up to sign, among the four translates indexed by `0,a,b,a+b`. The program checks every accepted leaf again, enumerating all its subsets by cardinality and computing the literal sums. It then measures the marked and physical run lengths separately.

The second program forms a bitset from the literal marked subset sums. It checks disjointness from a circular shift by `a`, unites the two bitsets when possible, and checks a circular shift of that union by `b`. The independently generated full leaf list agrees byte for byte. The records in `leaves.csv` are rank, parity mask, and exterior pair. Bit zero of the mask specifies the physical parity of the coin projecting to 1.

The earlier shift-ten classification computed general orbit counts in small rank, and its four-position supplement enumerated configurations designating four powers through rank nine. These checks fix seven or eight designated positions, test every lift and exterior pair at the stated ranks, and distinguish a marked obstruction from a physical one. These finite results do not give the minimum physical run length at larger ranks.

## Reproduction

With Python 3 and bubblewrap on Linux, run from this directory.

```sh
./replay.sh | diff - results.json
./replay.sh --keys | diff - leaves.csv
./replay.sh --unions | diff - leaves.csv
```

The recorded verification used a network-isolated sandbox at niceness 19. The first result replay took 0.59 seconds and the independent leaf-list replay took 0.33 seconds on the verification host. OpenAI Codex implemented and ran the checks under the research director's direction.
