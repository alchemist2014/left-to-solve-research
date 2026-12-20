// Direct segment-level optimizer for a separate small sample on raw.txt.
// This code receives no chain lengths, offsets, or recovery formulas.
#pragma once
#include "audit.hpp"

namespace audit {

struct DirectGraph {
    struct Link {
        int u, v;
        Dist w;
        bool forward, back;
    };
    struct Step { int to, id; };
    int n;
    Dist total = 0;
    std::vector<Link> links;
    std::vector<int> degree;
    std::vector<std::vector<Step>> out, in;
    explicit DirectGraph(int size) : n(size), degree(n), out(n), in(n) {}

    void add(int u, int v, Dist w, bool forward, bool back) {
        require(u >= 0 && u < n && v >= 0 && v < n, "bad raw endpoints");
        require(w > 0 && w <= INF / 64 - total, "raw length outside safe exact range");
        require(links.size() < size_t(INT_MAX / 4), "too many raw edges");
        total += w;
        int id = int(links.size());
        links.push_back({u, v, w, forward, back});
        ++degree[u];
        ++degree[v];
        if (forward) {
            out[u].push_back({v, id});
            in[v].push_back({u, id});
        }
        if (back) {
            out[v].push_back({u, id});
            in[u].push_back({v, id});
        }
    }

    int step(int u, int id) const {
        const Link& e = links.at(id);
        if (e.u == u && e.forward) return e.v;
        if (e.v == u && e.back) return e.u;
        throw std::runtime_error("raw direction or incidence mismatch");
    }
};

// For an infinite prediction, prove disconnection by exploring from both
// ends on the raw graph. Whichever side exhausts first gives the cut.
class Reachability {
    const DirectGraph& graph;
    std::vector<int> mark, forward, backward;
    int stamp = 0;
public:
    explicit Reachability(const DirectGraph& raw) : graph(raw), mark(raw.n) {}

    bool reachable(int s, int t, int failed) {
        if (s == t) return true;
        if (stamp == INT_MAX) {
            std::fill(mark.begin(), mark.end(), 0);
            stamp = 0;
        }
        ++stamp;
        mark[s] = stamp;
        mark[t] = -stamp;
        forward.assign(1, s);
        backward.assign(1, t);
        auto expand = [&](std::vector<int>& side, int u, int label) {
            for (auto [v, e] : label > 0 ? graph.out[u] : graph.in[u]) {
                if (e == failed || mark[v] == label) continue;
                if (mark[v] == -label) return true;
                mark[v] = label;
                side.push_back(v);
            }
            return false;
        };
        for (size_t i = 0; i < forward.size() && i < backward.size(); ++i) {
            if (expand(forward, forward[i], stamp) || expand(backward, backward[i], -stamp))
                return true;
        }
        return false;
    }
};

class PhysicalTrip {
    // A* starts from the actual tail or source. The clear distances are
    // admissible after any single deletion. Each search forbids the raw
    // ID in both directions, including along a parallel road.
    using Entry = std::tuple<Dist, Dist, int>;
    std::vector<Dist> best;
    std::vector<int> seen, below, left, right;
    std::vector<Entry> heap;
    std::vector<std::array<Dist, 3>> cache;

    Dist astar(int id, int start) {
        require(searches < INT_MAX, "too many raw searches");
        ++searches;
        if (clear[start] == INF) return INF;
        int cut = below.empty() ? -1 : below[id];
        const std::greater<Entry> later;
        heap.clear();
        heap.emplace_back(clear[start], clear[start], start);
        best[start] = 0;
        seen[start] = searches;
        while (!heap.empty()) {
            std::pop_heap(heap.begin(), heap.end(), later);
            auto [bound, h, u] = heap.back();
            heap.pop_back();
            Dist length = bound - h;
            if (best[u] != length) continue;
            ++settled;
            if (u == t) return length;
            // The minimum A* key is a lower bound. If the selected
            // clear suffix avoids the deletion, the same key is attained.
            if (!below.empty() &&
                (cut < 0 || left[u] < left[cut] || left[u] >= right[cut]))
                return bound;
            for (auto [v, e] : graph.out[u]) {
                if (e == id || clear[v] == INF) continue;
                Dist next = length + graph.links[e].w;
                if (seen[v] != searches || next < best[v]) {
                    seen[v] = searches;
                    best[v] = next;
                    heap.emplace_back(next + clear[v], clear[v], v);
                    std::push_heap(heap.begin(), heap.end(), later);
                }
            }
        }
        return INF;
    }

public:
    const DirectGraph& graph;
    int s, t;
    std::vector<Dist> clear;
    int searches = 0, failures = 0;
    std::uint64_t settled = 0, labels = 0;

    PhysicalTrip(const DirectGraph& raw, int source, int destination)
        : best(raw.n), seen(raw.n), cache(raw.links.size(), {-1, -1, -1}),
          graph(raw), s(source), t(destination), clear(raw.n, INF) {
        using State = std::pair<Dist, int>;
        std::priority_queue<State, std::vector<State>, std::greater<State>> open;
        open.emplace(0, t);
        clear[t] = 0;
        while (!open.empty()) {
            auto [length, u] = open.top();
            open.pop();
            if (clear[u] != length) continue;
            for (auto [v, id] : graph.in[u]) {
                Dist next = length + graph.links[id].w;
                if (next < clear[v]) {
                    clear[v] = next;
                    open.emplace(next, v);
                }
            }
        }
        require(clear[s] < INF, "unreachable raw trip");
    }

    // Optional acceleration for the large profile audit only. Choose a
    // shortest suffix at every reachable raw vertex. A deleted physical
    // ID can be a departing tree arc in only one direction since weights
    // are positive. Descendants of that tail are exactly the origins
    // whose selected suffixes use the deleted ID.
    void index_suffixes() {
        int n = graph.n;
        below.assign(graph.links.size(), -1);
        left.assign(n, -1);
        right.assign(n, 0);
        std::vector<int> child(n, -1), sibling(n, -1);
        for (int x = 0; x < n; ++x) {
            if (x == t || clear[x] == INF) continue;
            bool found = false;
            for (auto [y, id] : graph.out[x]) {
                if (graph.links[id].w + clear[y] != clear[x]) continue;
                require(below[id] < 0, "physical ID used in both tree directions");
                below[id] = x;
                sibling[x] = child[y];
                child[y] = x;
                found = true;
                break;
            }
            require(found, "missing clear successor");
        }
        // Iterative preorder, using bitwise complement as an exit marker.
        std::vector<int> work{t};
        int clock = 0;
        while (!work.empty()) {
            int x = work.back();
            work.pop_back();
            if (x < 0) {
                right[~x] = clock;
                continue;
            }
            left[x] = clock++;
            work.push_back(~x);
            for (int y = child[x]; y >= 0; y = sibling[y]) work.push_back(y);
        }
    }

    Dist search_from(int id, int start) {
        require(id >= 0 && id < int(graph.links.size()) && start >= 0 && start < graph.n,
                "invalid raw deletion query");
        return astar(id, start);
    }

    Dist distance(int id, int u) {
        const auto& e = graph.links.at(id);
        require(u == s || u == e.u || u == e.v, "not a raw endpoint or the source");
        Dist& answer = cache[id][u == s ? 0 : u == e.u ? 1 : 2];
        if (answer < 0) {
            answer = astar(id, u);
            if (u == s) ++failures;
        }
        return answer;
    }

    bool charge(int id, int u, Dist prefix, Ratio g) {
        Dist opt = distance(id, s);
        Dist tail = distance(id, u);
        return opt < INF && (tail == INF || (g.den && (prefix + tail) * g.den > opt * g.num));
    }

    Evaluation evaluate(const std::vector<int>& path, Ratio g) {
        int u = s;
        std::vector<bool> visited(graph.n);
        visited[s] = true;
        Evaluation result;
        for (int id : path) {
            int v = graph.step(u, id);
            require(!visited[v], "cyclic raw route");
            visited[v] = true;
            if (charge(id, u, result.length, g)) result.queries.push_back(id);
            result.length += graph.links[id].w;
            u = v;
        }
        require(u == t && (!g.den || result.length * g.den <= clear[s] * g.num),
                "invalid raw destination or clear cap");
        return result;
    }

    // A price-first search on the actual segment graph, independent of
    // the time-first macro search. No incumbent or chain data are used.
    // With a trace, continue after the first destination. Later prices
    // are no lower. Only strictly shorter destination labels can add a
    // frontier point, so discard prefixes that cannot shorten the trip.
    Score solve(Ratio g, std::vector<Score>* trace = nullptr) {
        if (trace) trace->clear();
        using State = std::tuple<int, Dist, int>;
        std::priority_queue<State, std::vector<State>, std::greater<State>> open;
        std::vector<Dist> earliest(graph.n, INF);
        open.emplace(0, 0, s);
        while (!open.empty()) {
            auto [price, length, u] = open.top();
            open.pop();
            if (length >= earliest[u] || length + clear[u] >= earliest[t]) continue;
            ++labels;
            earliest[u] = length;
            if (u == t) {
                if (!trace) return {price, length};
                trace->emplace_back(price, length);
                if (length == clear[s]) break;
                continue;
            }
            for (auto [v, id] : graph.out[u]) {
                Dist next = length + graph.links[id].w;
                if (next >= earliest[v] || clear[v] == INF ||
                        (g.den && (next + clear[v]) * g.den > clear[s] * g.num))
                    continue;
                open.emplace(price + charge(id, u, length, g), next, v);
            }
        }
        if (trace && !trace->empty()) return trace->front();
        throw std::runtime_error("never reached raw destination");
    }
};

}  // namespace audit
