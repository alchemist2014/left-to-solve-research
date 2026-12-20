#pragma once
#include "audit.hpp"

namespace audit {

struct PriceResult {
    int base;
    Score best;
    std::vector<Score> trace;
    std::uint64_t labels = 0;
};

// Optional cross-check, independently ordering the labels and calculating
// their charges. Group labels by integer spend, then process each group by
// earliest possible finish. Costs cannot decrease, so once a group empties
// no later one can re-open it. An earlier group suppresses an arrival at
// the same vertex only if it achieved equal or better travel time.
inline PriceResult price_sweep(const Trip& trip, Ratio g, bool frontier) {
    const auto& graph = trip.graph;
    const auto& target = trip.target;
    auto paid = [&](int a, Dist prior) {
        const auto& arc = graph.arcs[a];
        Dist optimum = trip.deleted[arc.edge];
        if (optimum == INF) return 0;
        int count = int(graph.edges[arc.edge].ids.size());
        if (target.recovery[a] == INF) return count;
        for (Dist offset : arc.turns) {
            if (g.den && (prior + 2 * offset + target.recovery[a]) * g.den > g.num * optimum)
                break;
            --count;
        }
        return count;
    };
    int base = 0;
    for (int u = trip.s; u != target.t;) {
        int a = target.parent[u];
        base += paid(a, trip.direct - target.clear[u]);
        u = graph.arcs[a].to;
    }
    PriceResult result{base, {base, trip.direct}, {}, 0};
    if (frontier) result.trace.push_back(result.best);
    if (base == 0) return result;
    // Spending as much as the selected shortest path cannot improve on
    // its length. Only lower prices can add a new point.
    using Label = std::pair<Dist, int>;
    using Queue = std::priority_queue<Label, std::vector<Label>, std::greater<Label>>;
    std::vector<Queue> layer(base);
    std::vector<Dist> earliest(graph.n, INF);
    layer[0].emplace(trip.direct, trip.s);
    for (int q = 0; q < base; ++q) {
        auto& current = layer[q];
        while (!current.empty()) {
            auto [f, u] = current.top();
            current.pop();
            if (f >= earliest[target.t]) break;
            if (f >= earliest[u]) continue;
            earliest[u] = f;
            ++result.labels;
            if (u == target.t) {
                if (result.best.first == base) result.best = {q, f};
                if (!frontier) return result;
                result.trace.emplace_back(q, f);
                break;
            }
            Dist length = f - target.clear[u];
            for (int a : graph.out[u]) {
                const auto& arc = graph.arcs[a];
                Dist estimate = length + arc.w + target.clear[arc.to];
                if (estimate >= earliest[arc.to] || estimate >= earliest[target.t] ||
                    (g.den && estimate * g.den > trip.direct * g.num)) continue;
                int cost = q + paid(a, length);
                if (cost < base) layer[cost].emplace(estimate, arc.to);
            }
        }
        if (earliest[target.t] == trip.direct) break;
        current = Queue();
    }
    if (frontier) std::reverse(result.trace.begin() + 1, result.trace.end());
    return result;
}

}  // namespace audit
