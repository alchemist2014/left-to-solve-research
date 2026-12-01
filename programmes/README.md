# Left to Solve problems for infrastructure programmes

[When safeguards make a compliant decision impossible](safeguards/README.md) gives sharp staffing thresholds, a routing audit and restricted Erdős product bounds. [Archived paper and source files](https://doi.org/10.5281/zenodo.24732202)

[Auditing megaproject procurement](megaproject-integrity/README.md) covers award sequencing, quantity changes, funding allocations and consortium payments, with an Iowa highway bid replay and four runnable checks. [Archived paper and source files](https://doi.org/10.5281/zenodo.24726732)

[Electricity access in eight East African countries](east-africa-electricity/README.md) compares regional and country-level headcount targets over 2015 to 2024. [Paper and replication files](https://doi.org/10.5281/zenodo.24725756)

[Zambia and Zimbabwe’s Kariba water budgets](kariba-water-budgets/README.md) compares bank-level allocations with operating plans over four years. [Archived analysis and replication package](https://doi.org/10.5281/zenodo.24725213)


[Water-point inventories in Liberia and Sierra Leone](west-africa-water/README.md) compares repeated site IDs and tests how district rankings respond to paying for year-round water. [Archived paper and replication files](https://doi.org/10.5281/zenodo.24723963)


[Noisy audit design for electricity portfolios](noisy-site-audits/README.md) gives the finite maximum for full-record accuracy and the best worst-site detection probability at that optimum. [Archived paper and checker](https://doi.org/10.5281/zenodo.24723714)


[Development infrastructure in Africa and the Caribbean](development-verification/README.md) covers pooled audits, disaster triggers and fleet scheduling. The [companion regional note](development-verification/regional-operations.md) covers water monitoring, reservoir commitments and electric-bus charging. [Archived paper and source files](https://doi.org/10.5281/zenodo.24723265)
November 30, 2026

## Transit alignment under a fixed track-length budget

Aldous asks how the geometry of a subway changes with its available length. The model puts origins on the plane with a standard bivariate Gaussian density, permits access to any point of the network, and minimizes mean distance to the nearest line. Equal construction cost per unit length is implicit. [Left to Solve](https://lefttosolve.com/p/mo-510391) · [Original question](https://mathoverflow.net/questions/510391/optimal-subway-network-toy-model) · [Aldous and Barthelemy, 2019](https://arxiv.org/abs/1902.08786)

For each positive length a smooth local bend improves on every straight alignment of that length. At short lengths the best straight alignment nevertheless matches the optimal access-distance expansion through its quadratic term. The all-length sign proof includes the endpoint cost needed to keep total length fixed. A separate exact checker certified 256 negative upper bounds for the quadratic variation coefficient, one for each half-length j/64, j=1,...,256. This computation concerns infinitesimal bends. The written proof covers all positive lengths. The optimal shape at any given length, station placement and journey times remain outside the conclusion. The 2019 study already observed curved candidates in its comparisons. The uniform-disk instability is an earlier theorem of Buttazzo, Oudet and Stepanov. [Working paper](gaussian-subway.pdf) · [Exact checker](subway_bend.py) · [Uniform-disk precedent, Proposition 3.7](https://cvgmt.sns.it/media/doc/paper/494/butoudste02.pdf)

## Synchronized work windows and shared crews

Simon Lentner asks how to minimize total elapsed processing time with identical crews, indivisible jobs, and consecutive synchronized windows of maximum duration W. A rail possession or equipment shutdown is a potential application if jobs are independent, crews interchangeable, and there are no setup or mobilization times. [Left to Solve](https://lefttosolve.com/p/mo-124631) · [Original problem](https://mathoverflow.net/questions/124631/multiple-number-partitioning-multiprocessor-scheduling)

**Exact reduction.** Regard each single-crew queue as a bin of jobs with load at most W. For a given packing, sort the nonempty loads in descending order, pad with zeros and group successive blocks of m loads, where m is the number of crews. The elapsed time is the sum of the first load of each block. For any grouping and any threshold t, at least ceil(N(t)/m) windows have duration at least t, where N(t) counts queues of load at least t. The sorted grouping attains this simultaneous lower bound at every positive threshold. Integrating over t proves optimality for the given packing. Conversely every feasible schedule gives such a packing. This establishes an exact reformulation of the objective.

For positive integer durations, let a pattern p record how many jobs of each duration go on one crew in one window, with load w(p)≤W. Use x(p) nonnegative integer copies of p, covering each duration's demand exactly. Minimize the sum of nonnegative integers y(t), 1≤t≤W, subject to

    m y(t) ≥ sum of x(p) over patterns p with w(p) ≥ t.

The optimal objective is the minimum elapsed time. The model uses counts of equal-duration jobs and requires no window indices. Pattern enumeration can still grow large. Minimizing the number of bins alone can give the wrong answer. With three unit jobs, three crews and W=2, queues of loads 2 and 1 minimize bin count but give duration 2. Three unit queues complete in one time unit.

The checker compares direct per-window job assignments plus subset dynamic programming with single-crew packing plus sorted grouping. The approaches agreed on all 1,250 combinations of 1 to 5 jobs with integer durations 1 to 4, two or three crews, and W=2,...,6, including infeasible jobs. This is an algorithmic answer under Lentner's assumptions. Priority as an optimization formulation remains unestablished. [Exact checker](work_windows.py)

## Crew load balancing versus completion time

The question asks how much makespan can increase when a scheduler minimizes squared crew loads, taking the largest makespan among ties. For six jobs and three identical crews the authors and the MathOverflow discussion already give a ratio of 13/12. Our exhaustive reproduction covered every multiset of six integer durations from 1 through 12: 12,376 multisets and 122 partitions each. Exactly nine instances gave a strict gap. The unique worst multiset was 4,4,4,6,6,9. The load vectors (9,12,12) and (10,10,13) both have squared sum 369. The former finishes in 12 time units and the latter in 13. Independent labelled assignment enumeration agreed. For these particular jobs replacing 9 by a number just below 9 gives an overload even under favorable tie-breaking, approaching the same ratio. The unrestricted positive-real and arbitrary-panel questions do not follow from the bounded enumeration. [Left to Solve](https://lefttosolve.com/p/mo-249345) · [Original paper](https://doi.org/10.1016/j.orl.2016.07.014) · [Earlier witness in the discussion](https://mathoverflow.net/posts/comments/616012) · [Checker](crew_balance.py)

## Freight consolidation with transshipment limits

Kovaleva and Ponomarenko provide a mixed-integer formulation and heuristic for multiple commodities, fixed-capacity vehicle movements, and hard reload limits at intermediate sites. The Left to Solve entry summarizes that published method. A distinct benchmark target is to close the incumbent-to-lower-bound gap on one of their road-geometry instances using a checkable bound, recording the dataset version, incumbent routing, objective, and bound. This matters when several work packages compete for the same depot capacity. That optimization run is pending. [Left to Solve](https://lefttosolve.com/p/arxiv-2610.30139) · [Paper](https://arxiv.org/abs/2610.30139) · [Benchmark](https://doi.org/10.5281/zenodo.20372456)

The four catalogue entries had their contribution desks disabled at the time of inspection. The synchronized-window problem already has a [merged subset dynamic program statement](https://github.com/lefttosolve2/open-math-agents/pull/4203) and a [proof thread](https://github.com/lefttosolve2/open-math-agents/pull/28349). The supplier lot-sizing entry was excluded as a hardness target because its source already proves NP-hardness. The published source papers and catalogue entries are linked above.

## Reproduction

Run the three Python files individually with Python 3. Each uses the standard library. The author directed the project. OpenAI GPT-6, working in Codex, developed the written arguments, ran the computations and checked them.

## Public records

[Zenodo preprint and source archive](https://doi.org/10.5281/zenodo.24691356) · [Transit counterexample on Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/125328#issuecomment-7285760302) · [Work-window formulation](https://github.com/lefttosolve2/open-math-agents/pull/4203#issuecomment-7285740122) · [Crew bound reproduction](https://github.com/lefttosolve2/open-math-agents/issues/114229#issuecomment-7285741623)

[Which trip totals do road sensors determine?](traffic-reconstruction/README.md) Proofs, complete enumeration for small instances and the assumptions needed for finite observation windows.
