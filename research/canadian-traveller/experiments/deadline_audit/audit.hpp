// Independent exact checker for the two single-deletion road archives.
// Integer centimetres throughout. No dependency on the study solver.
#pragma once
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace audit {

using Dist = std::int64_t;
using Score = std::pair<int, Dist>;  // queries, clear travel
constexpr Dist INF = std::numeric_limits<Dist>::max() / 4;

inline void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Ratio {
    const char* name;
    Dist num, den;
    Dist cap(Dist optimum) const {
        return den == 0 ? INF : optimum * num / den;
    }
};
constexpr std::array<Ratio, 8> RATIOS{{
    {"1", 1, 1}, {"1.05", 21, 20}, {"1.10", 11, 10}, {"1.25", 5, 4},
    {"1.5", 3, 2}, {"2", 2, 1}, {"3", 3, 1}, {"arrival", 1, 0}
}};

struct Edge {
    int u, v;
    std::vector<int> ids;
};
struct Arc {
    int from, to, edge;
    Dist w;
    std::vector<Dist> turns;  // offsets of tails that can still return
};

struct Graph {
    int n, segments = 0;
    Dist total = 0;
    std::vector<Edge> edges;
    std::vector<Arc> arcs;
    std::vector<std::vector<int>> out, in;

    explicit Graph(int vertices) : n(vertices), out(n), in(n) {}
    void add(int u, int v, Dist w, const std::vector<int>& ids,
             const std::vector<Dist>& forward, const std::vector<Dist>& backward) {
        require(u != v && u >= 0 && u < n && v >= 0 && v < n, "invalid endpoints");
        require(w > 0 && w <= INF / 64 - total, "weight outside safe exact range");
        require(!ids.empty() && ids.size() <= size_t(INT_MAX / 4 - segments),
                "invalid number of physical IDs");
        total += w;
        segments += int(ids.size());
        int edge = int(edges.size());
        edges.push_back({u, v, ids});
        auto add_arc = [&](int x, int y, const std::vector<Dist>& turns) {
            if (turns.empty()) return;
            require(turns.size() <= ids.size() && turns.front() == 0 &&
                    turns.back() < w && std::adjacent_find(turns.begin(), turns.end(),
                        std::greater_equal<Dist>()) == turns.end(), "bad reversal offsets");
            int a = int(arcs.size());
            arcs.push_back({x, y, edge, w, turns});
            out[x].push_back(a);
            in[y].push_back(a);
        };
        add_arc(u, v, forward);
        add_arc(v, u, backward);
    }
    int departure(int u, int e) const {
        for (int a : out[u]) if (arcs[a].edge == e) return a;
        throw std::runtime_error("not a permitted departure");
    }
};

struct Target {
    const Graph& graph;
    int t;
    std::vector<Dist> clear, recovery;
    std::vector<int> parent;
    std::vector<bool> indexed;
    std::vector<std::vector<std::pair<int, Dist>>> changed;
    std::uint64_t scanned = 0, settled = 0;

    Target(const Graph& g, int target, const std::vector<int>& sites)
        : graph(g), t(target), clear(g.n, INF), recovery(g.arcs.size()),
          parent(g.n, -1), indexed(g.n, false), changed(g.n) {
        require(t >= 0 && t < g.n, "bad target");
        for (int s : sites) {
            require(s >= 0 && s < g.n && !indexed[s], "bad or repeated site");
            indexed[s] = true;
        }
        using Entry = std::pair<Dist, int>;
        std::greater<Entry> later;
        std::priority_queue<Entry, std::vector<Entry>, decltype(later)> queue(later);
        clear[t] = 0;
        queue.emplace(0, t);
        // The archived base route uses the first strictly improving update,
        // breaking permanent-label ties by vertex and parallel ties by ID.
        while (!queue.empty()) {
            auto [d, v] = queue.top();
            queue.pop();
            if (clear[v] != d) continue;
            for (int a : g.in[v]) {
                const Arc& arc = g.arcs[a];
                int u = arc.from;
                if (d + arc.w < clear[u]) {
                    parent[u] = a;
                    clear[u] = d + arc.w;
                    queue.emplace(clear[u], u);
                }
            }
        }
        // A physical deletion can invalidate selected shortest suffixes
        // only inside the subtree whose top arc it removes.
        for (size_t a = 0; a < g.arcs.size(); ++a) recovery[a] = clear[g.arcs[a].from];
        std::vector<std::vector<int>> children(g.n);
        for (int u = 0; u < g.n; ++u) if (parent[u] >= 0)
            children[g.arcs[parent[u]].to].push_back(u);
        std::vector<int> order, stack{t}, left(g.n, -1), size(g.n, 1);
        while (!stack.empty()) {
            int u = stack.back();
            stack.pop_back();
            left[u] = int(order.size());
            order.push_back(u);
            for (int child : children[u]) stack.push_back(child);
        }
        for (auto it = order.rbegin(); it != order.rend() && *it != t; ++it)
            size[g.arcs[parent[*it]].to] += size[*it];

        std::vector<Dist> scratch(g.n);
        std::vector<int> affected;
        std::vector<Entry> heap;
        for (int root : order) {
            if (root == t) continue;
            int lo = left[root], hi = lo + size[root];
            auto inside = [&](int u) { return left[u] >= lo && left[u] < hi; };
            int cut = g.arcs[parent[root]].edge;
            // Delete the entire physical link. For every vertex in the
            // affected subtree, try each first exit to an unaffected
            // vertex. Its old shortest suffix is still valid in full.
            scanned += size[root];
            affected.clear();
            heap.clear();
            for (int i = lo; i < hi; ++i) {
                int x = order[i];
                if (indexed[x]) affected.push_back(x);
                Dist d = INF;
                for (int a : g.out[x]) {
                    const Arc& arc = g.arcs[a];
                    if (arc.edge != cut && !inside(arc.to))
                        d = std::min(d, arc.w + clear[arc.to]);
                }
                scratch[x] = d;
                if (d < INF) heap.emplace_back(d, x);
            }
            // One reverse search per cut, using ordinary path lengths.
            // Stop only once the departing tail and every affected site
            // are permanent, or the reachable portion is exhausted.
            int wanted = int(affected.size()) + !indexed[root];
            std::make_heap(heap.begin(), heap.end(), later);
            while (!heap.empty()) {
                std::pop_heap(heap.begin(), heap.end(), later);
                auto [d, x] = heap.back();
                heap.pop_back();
                if (d != scratch[x]) continue;
                ++settled;
                if ((indexed[x] || x == root) && --wanted == 0) break;
                for (int a : g.in[x]) {
                    const Arc& arc = g.arcs[a];
                    int y = arc.from;
                    if (arc.edge != cut && inside(y) && d + arc.w < scratch[y]) {
                        scratch[y] = d + arc.w;
                        heap.emplace_back(scratch[y], y);
                        std::push_heap(heap.begin(), heap.end(), later);
                    }
                }
            }
            recovery[parent[root]] = scratch[root];
            for (int s : affected) changed[s].emplace_back(cut, scratch[s]);
        }
    }
};

struct Evaluation {
    Dist length = 0;
    std::vector<int> queries;
};

struct Trip {
    const Target& target;
    const Graph& graph;
    int s, mandatory = 0;
    Dist direct;
    std::vector<int> base;
    std::vector<Dist> deleted;
    std::uint64_t expanded = 0;

    Trip(const Target& index, int source)
        : target(index), graph(index.graph), s(source), direct(index.clear.at(s)),
          deleted(graph.edges.size(), direct) {
        require(target.indexed[s] && direct < INF, "unindexed or unreachable source");
        for (auto [e, d] : target.changed[s]) {
            deleted[e] = d;
            if (d == INF) mandatory += int(graph.edges[e].ids.size());
        }
        for (int u = s; u != target.t;) {
            const Arc& arc = graph.arcs.at(target.parent[u]);
            base.push_back(arc.edge);
            u = arc.to;
        }
    }

    // Spell out each raw tail for witness replay, preserving travel order.
    Evaluation evaluate(const std::vector<int>& path, Ratio ratio) const {
        int u = s;
        Evaluation answer;
        std::vector<bool> seen(graph.n);
        seen[u] = true;
        for (int e : path) {
            int a = graph.departure(u, e);
            const Arc& arc = graph.arcs[a];
            const Edge& edge = graph.edges[e];
            require(!seen[arc.to], "cyclic witness");
            seen[arc.to] = true;
            if (deleted[e] < INF) {
                for (size_t k = 0; k < edge.ids.size(); ++k) {
                    if (target.recovery[a] == INF || k >= arc.turns.size() ||
                        answer.length + 2 * arc.turns[k] + target.recovery[a] >
                            ratio.cap(deleted[e])) {
                        size_t j = u == edge.u ? k : edge.ids.size() - 1 - k;
                        answer.queries.push_back(edge.ids[j]);
                    }
                }
            }
            answer.length += arc.w;
            u = arc.to;
        }
        require(u == target.t && answer.length <= ratio.cap(direct),
                "wrong destination or missed clear cap");
        return answer;
    }

    int fee(int a, Dist arrival, Ratio ratio, Dist clear_cap) const {
        const Arc& arc = graph.arcs[a];
        Dist optimum = deleted[arc.edge];
        if (optimum == INF) return 0;
        int n = int(graph.edges[arc.edge].ids.size());
        if (target.recovery[a] == INF) return n;
        Dist time = (optimum == direct ? clear_cap : ratio.cap(optimum))
                    - arrival - target.recovery[a];
        if (time < 0) return n;
        if (time >= 2 * arc.turns.back()) return n - int(arc.turns.size());
        auto first_late = std::upper_bound(arc.turns.begin(), arc.turns.end(), time / 2);
        return n - int(first_late - arc.turns.begin());
    }

    // Independent optimization. Start with only our shortest clear path.
    // The queue orders by a lower bound on clear arrival time, then spend.
    // At a fixed vertex, permanent labels therefore arrive in increasing
    // travel time. Keep each strict price improvement. An earlier prefix
    // with no higher price can always take the same suffix at no extra
    // charge. Positive travel times eliminate cycles by this same test.
    // The optional trace contains the baseline and each strict score
    // improvement. Retain the cheapest point if baseline lengths tie.
    Score solve(Ratio ratio, std::vector<Score>* trace = nullptr) {
        const auto initial = evaluate(base, ratio);
        Score best{int(initial.queries.size()), initial.length};
        if (trace) trace->assign(1, best);
        Dist cap = ratio.cap(direct);
        using State = std::tuple<Dist, int, int>;
        std::priority_queue<State, std::vector<State>, std::greater<State>> queue;
        queue.emplace(direct, 0, s);
        std::vector<int> cheapest(graph.n, INT_MAX);
        expanded = 0;
        while (!queue.empty()) {
            auto [finish, price, u] = queue.top();
            queue.pop();
            if (!best.first && finish >= best.second) break;
            if (price >= cheapest[u] || Score{price, finish} >= best) continue;
            cheapest[u] = price;
            ++expanded;
            if (u == target.t) {
                best = {price, finish};
                if (trace) trace->push_back(best);
                continue;
            }
            Dist arrival = finish - target.clear[u];
            for (int a : graph.out[u]) {
                const Arc& arc = graph.arcs[a];
                int v = arc.to;
                Dist lower = arrival + arc.w + target.clear[v];
                if (lower > cap || lower >= INF || price >= cheapest[v]) continue;
                int spent = price + fee(a, arrival, ratio, cap);
                if (spent < cheapest[v] && Score{spent, lower} < best)
                    queue.emplace(lower, spent, v);
            }
        }
        return best;
    }
};

}  // namespace audit
