# Exact finite checks of the least common digit width

For g=i−j>0, put A=D+ip and B=D+jp. The original test uses D=gd with 1≤d≤p/2 and gcd(p,D)=1. For each sign it asks which residues modulo p² occur as Ax±By with integer coordinates 0≤x<p+u, 0≤y<p+v.

The proposed least equal width is p+d. For the plus sign, the specified missing residue at width p+d−1 is B(p−2)+(A−B)(p−1). Both claims passed every case below. The checks also tested the stronger formula that, for 0≤u≤p−d and 0≤v≤d, the missing plus residues are exactly

    { A b − B r mod p² | d+u ≤ b ≤ p−1, 1 ≤ r ≤ d−v }.

There should be (p−d−u)(d−v) of them. For the minus sign translate the missing set by −B(p+v−1). Coverage at width p+d and failure at width p+d−1 imply minimality in each tested case by nesting.

## Ranges and results

| Test | Original | Additional |
|---|---:|---:|
| Parameter tuples | 5,762 | 7,614 |
| Tuples with composite p | 2,872 | 3,682 |
| Signed covers at the proposed threshold | 11,524 | 15,228 |
| Explicit missing plus residues one step below | 5,762 | 7,614 |
| Signed width pairs tested | 190,660 | 200,432 |
| Residue positions checked | 364,216,724 | 508,612,720 |

The original sweep takes every integer p from 2 to 65, g from 1 to 6, j in {0,1}, and d from 1 through floor(p/2) subject to gcd(p,gd)=1. Each tuple tests both signs at every equal width p through p+d. Through p=20 the sweep checks every rectangular width pair in the displayed ranges, covering 562 entire grids.

The additional sweep takes the same p,g,j and every 1≤D<p with gcd(p,gD)=1 outside the original parametrization. Define d as D times the inverse of g modulo p, using residues 1 through p−1. If 2d>p, exchange A and B and set d to p−d. This exchange occurred 5,756 times. It preserves the plus set for equal widths and negates the difference set. After ordering the coefficients this way, the checker tests every equal width p through p+d and both signs.

## Method and limitations

The checker builds the attainable residues independently by rotating binary masks of the two progressions. It grows a square by one row and one column at each increment, or enumerates all rows separately at each rectangular height. It compares the entire complement against the predicted set and checks its size. For the original parameters through p=9 a second loop enumerates every coordinate pair directly, giving 3,656 signed comparisons. The counts above include repeated tests of the same residue for different parameters, signs and widths.

This finite audit by OpenAI Codex under the research director's direction concerns the square-modulus variant of the [published digit construction](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/johnson-nearly-sidon-blocks/construction.md). It does not by itself prove an unrestricted theorem about widths or the asymptotic sumset question.

On Linux with Python 3.10 or newer and bubblewrap, run the following command in this folder. No output indicates a match.

```sh
sh replay.sh | diff - results.json
```
