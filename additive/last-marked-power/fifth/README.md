# The parity of a fifth designated projected power

In modulus `N = 2^n+10 = 2M`, designate five coins projecting to the positive values 1, 2, 4, 8 and 16 in that order modulo M. A parity mask chooses one lift at each position. Exterior coins are unordered and identified up to individual signs, represented in `1,...,M-1`. This omits the half-period. All counts refer to a specified marked block. Every accepted configuration has exactly `2^n` distinct subset sums modulo N.

| Rank | Exact configurations | At least two odd coins | Fifth marked coin odd | Fifth odd with another odd coin |
|---|---:|---:|---:|---:|
| 5 | 2 | 0 | 1 | 0 |
| 6 | 38 | 10 | 3 | 0 |
| 7 | 151 | 27 | 6 | 0 |
| 8 | 480 | 47 | 9 | 0 |
| 9 | 1,284 | 62 | 12 | 0 |
| 10 | 3,237 | 74 | 15 | 0 |

At rank five the five marked coins exhaust the set, and all 32 masks were tried. In every tested rank an odd fifth marked coin is the sole odd coin. The table verifies this implication in the indicated finite range.

## A fourth odd marked coin for all ranks at least five

Choose the four designated coins `1,2,M+4,M+8`, and add the binary coins `8,16,...,2^(n-2)`. The fourth marked coin is odd, as are the first and third. The half-period is absent. To check exactness, set `8K=2^(n-1)`. The sums using 1, 2 and the binary coins are precisely `U={8j+r : 0≤j<K, 0≤r≤3}`. The other two coins give four translates of U with offsets `0,12,8K+9,8K+13` modulo N. The first two occupy disjoint residue classes modulo eight, with all representatives at most `8K+7`. The last two occupy disjoint residue classes modulo eight between `8K+9` and `16K+8<N`. Thus all four translates are pairwise disjoint. The checker also tests every subset in each of ranks 5 through 18.

## Replay and coverage

For an exact partial list let its legal residues be the complement of its subset-sum differences. Initially every residue except zero is legal. The next coin x preserves exactness precisely when x is legal. The new legal set is the intersection of the old set with its shifts by both signs of x. This follows because a new difference includes x, minus x, or neither. The search visits both physical lifts of each marked projection and every increasing list of legal exterior representatives. Its pruning discards branches with too few possible remaining representatives.

Every accepted leaf is checked a second time with literal powerset enumeration. At ranks 5 through 7 the Python program also checks every unpruned candidate and compares the entire set of successful keys. The earlier shift-ten classification's five-position theorem concerns the existence of an even run. This computation tests the parity of a designated position itself.

Replay on Linux with bubblewrap, g++ and Python 3.

```sh
./replay.sh | diff - results.json
./replay.sh --leaves | diff - leaves.csv
```

In the CSV, each row gives rank, parity mask and exterior coins in ascending order. Bit zero is the parity above projected 1, and bit four the parity above projected 16. The files record all masks that occur and the joint distribution of total odd coins and fifth-coin parity. The isolated enumerator used niceness 19 and required 46.79 seconds for ranks 5 through 10, including compilation, on the verification machine. OpenAI Codex implemented and checked the computation under the project director's direction.
