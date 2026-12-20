"""Tree-cut recurrence for the sixteen-vertex example, exact integer arithmetic."""
from functools import cache
from fractions import Fraction
import json

if __package__:
    from .verify_binary import graph
else:
    from verify_binary import graph


def solve_frontier(costs, weights):
    _, _, edges, possible = graph(costs, weights, 0)
    length = {v:d for u,v,d in edges.values() if u == "s"}
    cheapest = {e:min(d for leaf,d in length.items() if leaf.startswith(e))
                for e in edges if isinstance(e,str)}
    certificate = {}

    @cache
    def visit(known):
        live = {state:w for state,w in possible.items() if known <= state}
        assert live
        total = sum(live.values())
        options = {}
        for leaf,d in length.items():
            if any(leaf.startswith(e) for e in known):
                continue
            value = d*total
            for size in range(1, 4):
                e = leaf[:size]
                failed_weight = sum(w for state,w in live.items() if e in state)
                if failed_weight:
                    value += cheapest[e] * failed_weight + visit(known | {e})
            options[leaf] = value
        key = " ".join(sorted(known))
        certificate[key] = {"mass":total, "costs":options}
        return min(options.values())

    accrued = visit(frozenset())
    informed = sum(w * min(d for v,d in length.items()
                           if not any(v.startswith(f) for f in state))
                   for state,w in possible.items())
    return accrued,informed,sum(possible.values()),certificate


if __name__ == "__main__":
    costs = [1000000,1022540,1061479,1146455]
    weights = [77819,79688,82603,287,9922,76886,81613]
    total, informed, mass, certificate = solve_frontier(costs, weights)
    assert 100 * total > 401 * (informed + 3 * mass)
    print(json.dumps({"arm_cost":total,"arm_optimum":informed,"total_weight":mass,
                      "states":len(certificate), "ratio_bound":str(Fraction(total,informed+3*mass)),
                      "certificate":certificate}, sort_keys=True, indent=2))

