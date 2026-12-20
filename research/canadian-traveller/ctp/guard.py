"""Shortest-route baselines and a guarded variant of the bridge policy."""
from .bridge import navigate
from .graph import Graph, shortest


def _approach(graph, s, t, attempt, policy, *, k=None, bitsource=None,
              notes=None, labels=None, fallback=navigate):
    """All three policies use identical shortest path ties and observations."""
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if k is not None:
        if type(k) is not int or k < 0:
            raise ValueError("invalid blockage bound")
        k = min(k, len(graph.edges))
    pos, walked, known, trail = s, 0, set(), []

    def backtrack():
        nonlocal pos, walked
        while trail:
            e = trail.pop()
            if not attempt(e):
                raise ValueError("the state of a traversed edge changed")
            pos = graph.other(e, pos)
            walked += graph.edges[e][2]
        if pos != s:
            raise AssertionError("failed return to the source")

    while pos != t:
        tail = (shortest(graph, t, known) if labels is None
                else labels(graph, t, frozenset(known)))
        if pos not in tail.dist:
            raise ValueError("no surviving route")
        f = len(known)
        # With every blockage identified the remaining shortest walk is open.
        # Taking it is no longer than rewinding and then following a shortest path.
        if (policy == "guarded" and f != k
                and 6*(walked + tail.dist[pos]) > (6+5*f)*tail.dist[s]):
            if notes is not None:
                notes.append(("switch", f, walked, tail.dist[pos], tail.dist[s]))
            backtrack()
            # Launch a fresh policy on the residual instance. No hidden failures
            # are exposed. The mapping translates exactly the physical edge IDs.
            ids = [e for e in range(len(graph.edges)) if e not in known]
            if notes is not None:
                # All subsequent policy diagnostics refer to this residual
                # graph. The physical observation log always uses original IDs.
                notes.append(("residual-edge-map", tuple(ids)))
            residual = Graph(graph.n, (graph.edges[i] for i in ids))
            remaining = None if k is None else k - f
            fallback(residual, s, t, lambda i: attempt(ids[i]), k=remaining,
                     bitsource=bitsource, notes=notes)
            return
        for e in tail.up(pos):
            if not attempt(e):
                known.add(e)
                if k is not None and len(known) > k:
                    raise ValueError("blockage count exceeds bound")
                if notes is not None:
                    notes.append(("observed", e, pos, walked))
                if policy == "restart":
                    backtrack()
                break
            pos = graph.other(e, pos)
            walked += graph.edges[e][2]
            if policy != "replan":
                trail.append(e)


def restart(graph, s, t, attempt, **options):
    """After each failed edge, return to s and follow a shortest remaining path."""
    _approach(graph, s, t, attempt, "restart", **options)


def replan(graph, s, t, attempt, **options):
    """After each failure, take a current shortest path from the stopped vertex."""
    _approach(graph, s, t, attempt, "replan", **options)


def guarded(graph, s, t, attempt, **options):
    """Use local replanning while cumulative travel stays within a public bound."""
    _approach(graph, s, t, attempt, "guarded", **options)
