# Graph-cell differential audit

From the project root run `python3 -B -m checks.cells_audit`. It uses only the
standard library and the local project. A mismatch raises an explicit exception
even under `python3 -O`. Success prints aggregate JSON.

For each graph and closure set the audit builds an independent reference trace.
It uses edge erasure to identify bridges, descendant sets for DFS low values,
Bellman relaxation followed by a predecessor tie check for shortest paths, and
component searches on the retained initial shortest-path tree for availability.
It steps through each cap, keeps duplicate history marks, evaluates each
additive candidate's cubic sum directly, and recomputes both veto sets at every
possible record price. In prefix mode it tests each candidate against every
earlier marker with a nonempty available prefix. It evaluates the minimum of
the two squared thresholds in normalized units. It simulates movement and
retracing with physical edge IDs.

The production policy receives only an attempt callback, the visible closed
source edges and an exact tape of words. The audit compares every draw width,
action, note and terminal outcome. It runs the independent physical cost audit
on successful walks and checks return to the source on exhaustion.

The default generator uses seed 5487761. It covers the 729 assignments of
absent, open or closed to the six possible edges on four labeled vertices
with fixed lengths and terminals. It adds 2,600 random positive rational
multigraphs and 130 stars with parallel arms and forced failures. Each world
gets one tape for each of the history, additive and prefix policies. The tapes
deliberately favor rare pilot and marker branches. The counts describe test
coverage only. They cannot estimate probabilities or establish a competitive
guarantee.

The recorded run covered 10,377 policy executions, 70,370 attempted steps,
74,992 words and 87,729 notes. Of these runs 7,053 finished and 3,324 correctly
reported no route. Pilot increases changed 4,135 choices and vetoes prevented
1,545 changes. In 932 prefix decisions the markers raised the reference price
above the cheapest available fare.

To repeat the earlier two-mode audit, import `run` from
`checks.cells_audit.compare` and call `run(modes=("history", "additive"))`.
This reproduces all 6,918 earlier executions. Every world uses the same pair
of seeds regardless of the mode subset. The prefix and additive tapes begin
with identical shifts and orders and subsequently use different pilot widths.

The audit targets small graphs with distinct terminals. The reference uses
recursive traversal and deliberately slow direct formulas. The regular tests
separately cover deep trees and trivial trips.
