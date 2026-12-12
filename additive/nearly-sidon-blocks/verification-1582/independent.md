# Finite test of the signed interval identity in issue 1582

The [published construction](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks/construction.md) is due to the external project. This computational audit by OpenAI Codex under the research director's direction used its written argument. The checking program was developed independently of that project's software. This is a finite computational check. It cannot prove the asymptotic endpoint, the lower bound or priority.

For each row, the checker ran every choice of nonnegative r and s with r+s=h. It checked 28 signed modular covers of distinct colors and 13 full interval identities over 1,628,091 pairs of signed coarse multisets, including repeated colors, special points, and all-interior distinct colors.

| h | q | p | m | L | R | Size of A | Test |
|---|---|---|---|---|---|---|---|
| 2 | 2 | 349 | 85 | 122,499 | 3 | 178,500 | Prescribed size and Ruzsa tags |
| 2 | 3 | 37 | 15 | 1,443 | 4 | 8,394 | Three colors |
| 3 | 3 | 31 | 35 | 49,321 | 16 | 94,536 | All five possible carries |
| 2 | 2 | 7 | 7 | 63 | 3 | 561 | Direct enumeration control |

The first example uses the prescription with n=178,500. The cutoff for p is 350, and 349 is the last odd integer below it. Adding 56,481 digits to one special coarse point increased the cardinality from 122,019 to 178,500. Here A+A has 1,019,068,425 values in 756 intervals, and A−A has 1,954,837,871 values in 1,171 intervals. Their shortest intervals both have 244,997 values. These finite sets at fixed small q are far from the limiting density. The remaining rows test just the finite identity and do not require the asymptotic parameter choices.

## Method

Represent each attainable local digit sum by a bit. A negative digit x enters as L−1−x, so bit zero always corresponds to −s(L−1). Shifting and taking bitwise unions implements exact set addition. Reuse equal digit masks, and for two copies of the padded point verify the full interval on its original special subset, which suffices by containment.

Group all signed coarse multisets by their coarse sum d and take the union of the local masks at each d. A target missing at d can only come from d±j with 1≤j<h. Shift the neighboring masks by jL and require that every bit of the target interval be set. This tests the interval identity directly without assuming the proof's carry corrections. A separate check verifies those corrections for every achieved carry. The smallest example also compares literal signed sums of every ordered pair of the 561 marks against the full predicted union.

Across all cases, 1,507,797,524 pairs (coarse center, target offset) needed neighboring centers. A numerical target may be counted for multiple centers. For the order-three case, 2A−A alone had 338,715 such pairs over 81 incomplete masks. Every gap was filled.

## Reproduction

On Linux with Python 3 and bubblewrap, run from this folder. The comparison should print nothing.

```sh
sh independent.sh | diff - independent.json
```
