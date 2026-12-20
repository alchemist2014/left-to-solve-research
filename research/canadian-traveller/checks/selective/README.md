# Numerical certificates for selective returns

These checks reproduce the numerical part of [the manuscript](../../paper/selective.tex). They use the Python standard library and exact integer and rational arithmetic. Run from the project root.

```sh
python3 -B -m checks.selective
python3 -BO -m checks.selective --direct
python3 -B -m unittest tests.test_selective_prices
```

The two certificate commands produce the same JSON. The second additionally compares a direct sum of all 105 price options at every public pair vertex with the faster prefix-sum calculation. The ordinary command compares a periodic sample and the maximizing vertex. Proof obligations use explicit exceptions so both commands run under Python optimization. The `--static` and `--public` switches run one part alone. A successful result must agree with [the saved output](../results/selective_prices.json).

| File | Role |
| --- | --- |
| `params.py` | Fixed inequalities, two conditional induction margins on 4,096 rational intervals per setting, finite random bit and variation bounds |
| `static.py` | Logarithm intervals, supporting planes, selective return corrections, adaptive subdivision of the clipped price triangle |
| `pairs.py` | Column interpolation, observed-distance options, exact summation and all intersections for the public result |

The public calculation visits 223,077 candidate price pairs, including repetitions. The count-free calculation accepts 225 terminal polygons. The certificate bounds the full regions by convexity. These are deterministic checks of the arithmetic. Correctness of the online graph and history reductions is a separate mathematical question.

One proof revision moved a closing parenthesis in the intermediate low-price formula to put both terms inside the factor `m`. The three integrated lines already had the correct coefficients. The regression test verifies the linear identities on a basis and checks both settings at `v=.99, x=.88, y=.93`, where dropping the factor on the second term would make the estimated extra cost too small.

## Walking and replay

Run the graph checks separately from the arithmetic certificates. Adjust the
worker count for available resources.

```sh
python3 -B -m unittest discover -s tests -p 'test_selective*.py'
python3 -BO -m checks.selective.cases --jobs 6 --output walks.json
cmp walks.json checks/results/selective_walks.json
```

The [reference output](../results/selective_walks.json) has 53 entries.
There are 51 specified maps with independently variable physical closures.
The other two families have six slots each, on a complete four-vertex graph
and on a three-vertex graph with a loop and parallel edges. Each slot is
absent, open of weight 1 or 4, or closed of weight 1 or 4. They cover every
ordered pair of distinct terminals. For these two families the caps are
the initial optimistic distance, four thirds of that distance and the true
distance when the strict start inequality holds. On specified maps the
base cap is 1,000 times the unit in the report. The additional caps differ
by one unit times `2**-96`. The runner enumerates selected histories that
begin with a single recorded failure as well.

The saved check has 71,804 graph and closure assignments and 204,999 feasible
assignment and terminal pairs. From 448,321 phase starts the runner expanded
1,419,857 conditional leaves, counting 14,038 follow-on phases. It recorded
4,114,260 attempted steps, including blocked attempts. A second run at each
leaf consumed the same steps using only a replay tape. Successful premature
arrivals are allowed. No test reads a hidden distance inside the strategy.

The source in `walks.py` recomputes each conditional bin width independently
of the online `Rules` methods. The two runs use opposite ends of each bin.
The checker verifies the intended action at each draw and requires the
same notes and endpoint log. It sums exact probabilities over both return
settings and checks both setting biases. It compares travel with the
conditional price at coverage, and with the two-phase bound when the next
cap covers the true distance. Earlier caps are subject to the pathwise
check. Reference distances come from Floyd-Warshall. The two traversal
runs share the routing implementation. Replay checks locality and
reproducibility. It does not constitute independent verification of every
routing decision or an exhaustive test of the shift grid.

For shorter checks, pass `--group small` for the two slot families or
`--group new` for the new maps only. Only `--group all` (the default)
reproduces the full reference file.
