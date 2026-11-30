# Two fixed routes through a planned-closure calendar

Jamar Johnson · November 30, 2026

The source asks for two internally vertex-disjoint routes such that at least one stays open throughout each period. The routes are chosen once. The original discussion cites Wu's disjoint-path hardness result. An upstream proposal also describes a two-period reduction. Shared-risk routing is established literature. The question addressed here is which detour choices admit a small exact test when the two corridors have already been identified. [Left to Solve](https://lefttosolve.com/p/mo-370310) · [Original question and discussion](https://mathoverflow.net/questions/370310) · [Wu, 2012](https://doi.org/10.1016/j.disopt.2012.01.002) · [Upstream proposal](https://github.com/lefttosolve2/open-math-agents/pull/150848) · [Shared-risk routing](https://egres.elte.hu/www/tr-22-14.html)

**Binary choices.** Two corridors share only their terminals. Each has a sequence of stages with one or two alternative detours per stage. Detours within a stage are parallel and stages meet only at successive gates. Any closed edge on a selected detour closes that route for the period. Give each binary stage one Boolean choice variable. Duplicate its sole option for a compulsory stage. Give each period t one Boolean z(t), which may be true when the left route is down and false when the right route is down. For each occurrence of t in a left detour's outage list add the implication “selected implies z(t)”. For a right detour use “selected implies ¬z(t)”. Each implication is a two-literal clause.

If both routes fail in a period, the two implications conflict. If the routes cover all periods, each z(t) can be set consistently, with either value when both routes are up. Thus solving 2-SAT finds the fixed pair or certifies infeasibility. Its implication graph has size linear in the number of stages, periods, and listed detour-period incidences. Scanning closures per edge to construct the detour calendars is a separate input step. The result permits arbitrary, overlapping closures. If only a few stages have more than two options, enumerate the choices at those stages and apply the same test to each residual instance.

**Three choices on just one side suffice for NP-completeness.** Give each Boolean variable two periods, one for each signed literal. On the left have a binary stage for each variable. Choosing a truth value selects a detour closed only in the period of its false literal. On the right have a stage for each three-literal clause, with one detour per literal, closed only in that literal's period. A clause has a detour compatible with the whole left route precisely when it has a true literal. The construction has linear size in the 3-SAT input. A pair is verifiable in polynomial time. For nonempty formulas on at least one variable every route has at least one outage, so the no-all-period-route promise is preserved. To realize an undirected simple graph, give each corridor a private entry gate and each alternative a private degree-two internal vertex. Put its single closure on one edge and leave the other open. Private gates force any disjoint pair to use both corridors. This is a restricted-family consequence of SAT, with no claim of priority for general routing hardness.

The independent enumeration compared the binary encoding with direct route choice on all calendars with (left stages, right stages, periods) equal to (2,2,1), (2,1,2), (1,2,2) and (1,1,3). All 12,544 agreed. It also compared the ternary construction against Boolean evaluation on all 256 subsets of the eight signed three-variable clauses containing each variable once. The class of tests includes the empty formula and the unsatisfiable full set. A practical use would be screening detours for an outage or possession plan with fixed entry and exit points. Travel times, capacities and choice of corridor geometry require additional modeling. The separate Lean file verifies the period-separation equivalence and the equivalence between satisfying the formula and choosing one compatible literal detour per clause. The graph realization and the complexity bounds have written proofs. [Lean source](RouteLogic.lean) [Reproduction code](closure_routes.py)

## Reproduction

Run `python3 closure_routes.py` with standard Python. The partial formalization uses Lean 4.33.1 and the project’s pinned Mathlib.

## AI use and review

The author directed this project. OpenAI GPT-6, working in Codex, identified the source question, developed the arguments and verification code, and prepared the manuscript. This preprint has not been peer reviewed.

## Publication records

[Zenodo preprint and verification archive](https://doi.org/10.5281/zenodo.24696332) · [Corridor routing discussion](https://github.com/lefttosolve2/open-math-agents/pull/150848#issuecomment-7290970364)
