// Exact clear-time-first optimization of bounded interval-report frontiers.
#pragma once
#include "../deadline_audit/audit.hpp"
#include <string>

namespace interval_audit {

using namespace audit;
constexpr Ratio twice{"two", 2, 1};
constexpr int EXTRA = 20;
constexpr std::array<Dist,4> CAPS{10000, 25000, 50000, 0};  // 0 means unrestricted

// Enumerate every legal first interval, including overlong singletons.
// Prices[k] covers the last k positions in traversal order. Any cover of
// this suffix can be trimmed to disjoint intervals without raising cost.
inline std::vector<int> suffix_prices(const std::vector<Dist>& lengths, Dist cap) {
    require(cap >= 0 && lengths.size() <= size_t(INT_MAX / 4), "invalid cover input");
    const int n = int(lengths.size());
    std::vector<int> prices(n + 1, n + 1);
    prices[0] = 0;
    for (int i = n - 1; i >= 0; --i) {
        Dist width = 0;
        for (int j = i; j < n; ++j) {
            require(lengths[j] > 0 && lengths[j] <= INF - width, "unsafe segment length");
            width += lengths[j];
            if (j > i && cap && width > cap) break;
            prices[n-i] = std::min(prices[n-i], 1 + prices[n-j-1]);
        }
    }
    return prices;
}

inline int segment(const Edge& edge, int u, size_t i) {
    return edge.ids[u == edge.u ? i : edge.ids.size() - 1 - i];
}

struct Pricing {
    const std::vector<Dist>& lengths;
    Dist cap;
    std::vector<size_t> offset;
    std::vector<int> prices;

    Pricing(const Graph& graph, const std::vector<Dist>& cm, Dist maximum)
        : lengths(cm), cap(maximum) {
        offset.reserve(graph.arcs.size());
        prices.reserve(2 * size_t(graph.segments) + graph.arcs.size());
        std::vector<Dist> w;
        for (const auto& arc : graph.arcs) {
            const auto& edge = graph.edges[arc.edge];
            w.clear();
            for (size_t i = 0; i < edge.ids.size(); ++i)
                w.push_back(cm.at(segment(edge, arc.from, i)));
            auto fees = suffix_prices(w, cap);
            offset.push_back(prices.size());
            prices.insert(prices.end(), fees.begin(), fees.end());
        }
    }

    int fee(int a, int late) const { return prices[offset[a] + size_t(late)]; }
};

struct Reports {
    std::string ordered;
    Dist length = 0;
    int checks = 0, segments = 0;
};

// Evaluate every raw tail under its own deletion. Reconstruct report
// boundaries by a separate forward scan, checking each DP price and the
// ordered list of positions obtained from per-segment deletion tests.
inline Reports replay(const Trip& trip, const Pricing& table, const std::vector<int>& path) {
    auto raw = trip.evaluate(path, twice);
    Reports result;
    int u = trip.s;
    for (int e : path) {
        int a = trip.graph.departure(u, e);
        const auto& arc = trip.graph.arcs[a];
        const auto& edge = trip.graph.edges[e];
        int late = trip.fee(a, result.length, twice, 2 * trip.direct);
        int prior = result.checks;
        Dist width = 0;
        for (size_t i = edge.ids.size() - size_t(late); i < edge.ids.size(); ++i) {
            int id = segment(edge, u, i);
            require(raw.queries.at(result.segments) == id, "wrong physical late suffix");
            ++result.segments;
            Dist w = table.lengths[id];
            if (!width || (table.cap && width + w > table.cap)) {
                if (result.checks) result.ordered.push_back(' ');
                ++result.checks;
                width = 0;
            } else result.ordered.push_back(',');
            result.ordered += std::to_string(id);
            width += w;
        }
        require(result.checks - prior == table.fee(a, late), "wrong cover count");
        result.length += arc.w;
        u = arc.to;
    }
    require(size_t(result.segments) == raw.queries.size() && result.length == raw.length,
            "incomplete physical replay");
    return result;
}

// An arrival-only report is needed precisely at a tail with no recovery.
// Compute these static costs directly for this trip, paying zero on any
// chain whose deletion precludes travel from the source. Reverse integer
// Dijkstra through the baseline price gives the exact arrival-only minimum
// and suffix lower bounds. A higher value can never be used to improve the
// baseline, so it suffices to mark every such value as more than baseline.
inline std::vector<int> arrival_prices(const Trip& trip, const Pricing& table, int base) {
    const auto& graph = trip.graph;
    const auto& target = trip.target;
    std::vector<int> least(graph.n, base + 1);
    std::vector<std::vector<int>> queue(base + 1);
    least[target.t] = 0;
    queue[0].push_back(target.t);
    for (int paid = 0; paid <= base; ++paid) {
        auto& bucket = queue[paid];
        while (!bucket.empty()) {
            int v = bucket.back();
            bucket.pop_back();
            if (paid != least[v]) continue;
            for (int a : graph.in[v]) {
                const auto& arc = graph.arcs[a];
                int u = arc.from;
                if (least[u] <= paid) continue;
                int late = 0;
                if (trip.deleted[arc.edge] < INF) {
                    late = int(graph.edges[arc.edge].ids.size());
                    if (target.recovery[a] < INF) late -= int(arc.turns.size());
                }
                int value = paid + table.fee(a, late);
                if (value < least[u]) {
                    least[u] = value;
                    queue[value].push_back(u);
                }
            }
        }
    }
    require(least[trip.s] <= base, "invalid arrival bound");
    return least;
}

struct Solution {
    int base = 0, floor = 0, surcharge = 0;
    std::vector<Score> scores;
    std::uint64_t labels = 0;
    int passes = 0;
};

inline Solution solve(const Trip& trip, const Pricing& table, int extra = EXTRA) {
    require(extra >= 0 && extra <= INT_MAX / 4, "bad allowance");
    const auto& graph = trip.graph;
    const auto& target = trip.target;
    Solution result;
    result.base = replay(trip, table, trip.base).checks;
    for (int u = trip.s; u != target.t;) {
        int a = target.parent[u];
        const auto& arc = graph.arcs[a];
        if (trip.deleted[arc.edge] == INF)
            result.surcharge += table.fee(a, int(graph.edges[arc.edge].ids.size()));
        u = arc.to;
    }
    auto least = arrival_prices(trip, table, result.base);
    result.floor = least[trip.s];
    const Dist cap = 2 * trip.direct;
    int budget = std::min(result.base, result.floor + extra);
    // At each vertex, the key (prefix + clear suffix, paid) increases
    // along every extension in lexicographic order. A prefix that arrives
    // no later for no greater cost dominates all later extensions, since
    // late suffixes can only grow. Cycles are therefore dominated too.
    for (;;) {
        ++result.passes;
        std::vector<int> cheapest(graph.n, budget + 1);
        using Label = std::tuple<Dist, int, int>;
        std::priority_queue<Label, std::vector<Label>, std::greater<Label>> open;
        open.emplace(trip.direct, 0, trip.s);
        auto& scores = result.scores;
        scores.clear();
        while (!open.empty()) {
            auto [estimate, paid, u] = open.top();
            open.pop();
            if (paid >= cheapest[u] || paid + least[u] >= cheapest[target.t]) continue;
            cheapest[u] = paid;
            ++result.labels;
            if (u == target.t) {
                scores.emplace_back(paid, estimate);
                if (paid == result.floor) break;
                continue;
            }
            Dist prefix = estimate - target.clear[u];
            for (int a : graph.out[u]) {
                const auto& arc = graph.arcs[a];
                int v = arc.to;
                if (paid >= cheapest[v] || paid + least[v] >= cheapest[target.t]) continue;
                Dist lower = prefix + arc.w + target.clear[v];
                if (lower > cap) continue;
                int late = trip.fee(a, prefix, twice, cap);
                int next = paid + table.fee(a, late);
                if (next < cheapest[v] && next + least[v] < cheapest[target.t])
                    open.emplace(lower, next, v);
            }
        }
        if (scores.empty()) {
            require(budget < result.base, "no feasible baseline");
            budget = std::min(result.base, 2 * budget + 1);
            continue;
        }
        // Once the search finds a plan, every cheaper plan fits the same
        // budget. The minimum is now exact. Expand once more only if some
        // faster plan might fit within the requested additional spend.
        int through = scores.back().first + extra;
        if (budget < std::min(result.base, through) && scores.front().second > trip.direct) {
            budget = std::min(result.base, through);
            continue;
        }
        std::reverse(scores.begin(), scores.end());
        while (scores.back().first > through) scores.pop_back();
        return result;
    }
}

}  // namespace interval_audit
