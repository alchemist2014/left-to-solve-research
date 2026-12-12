# Tests of the square modulus digit cover

The [construction in issue 1582](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks/construction.md) uses several coprime moduli. This independent test keeps its order-two progression, endpoint and carry construction and replaces the modular digit families with

    L = p²
    Cᵢ = {x(D+ip) mod L | −D ≤ x < p+D},  i = 1,…,q.

OpenAI Codex developed the replacement and the checking program in separate passes under the research director's direction. The tests concern finite identities. They cannot prove an asymptotic claim, scientific priority or independent human review.

## Direct residue check

For each color pair i<j and all four sign choices, enumerate all pairs of digits and require exactly L distinct residues. The sweep takes q from 2 through 7, D equal to 1, 2 or 3 times lcm(1,…,q−1), and p=1+tD for 1≤t≤8 and p≤125. It also includes the triples (q,D,p)=(2,2,349), (3,2,37) and (4,6,61). Across 95 parameter triples, 2,024 signed covers included all 10,394,312 required residue targets.

## Complete interval tests

| q | D | p | m | L | Number of marks |
|---|---|---|---|---|---|
| 2 | 1 | 8 | 7 | 64 | 513 |
| 2 | 2 | 349 | 85 | 121,801 | 178,500 |
| 3 | 2 | 37 | 15 | 1,369 | 7,574 |
| 4 | 6 | 61 | 35 | 3,721 | 71,898 |

For each of the four signs (++, +−, −+, −−), enumerate all ordered pairs of coarse points and combine digit sums by exact bit shifts. Bit zero represents the minimum possible signed digit sum. Group by coarse sum d and test every bit in the required interval, using the contributions at d and d±1. Other coarse centers are too far away. For two padded inputs, a full cover by the original special digits suffices. The first row also checks literal sums over every ordered pair of marks.

All 16 identities held. Across the tests, 1,115,049,092 pairs of a coarse center and a target offset required a neighboring center. These counts include both orders of opposite signs and can count one numerical target at multiple centers.

The second row implements the prescribed-size rule. Its p is the largest odd integer below 350. The initial set has 126,375 marks. Adding 52,125 digits at one special point gives 178,500. The sumset has 1,013,261,763 values in 756 intervals and the difference set has 1,943,699,187 in 1,171 intervals. The shortest intervals in both have 243,601 values. The other rows test the finite identities without the size prescription.

Run from this directory on Linux with bubblewrap and Python 3.9 or newer. An exact match prints nothing.

```sh
sh replay.sh | diff - results.json
```
