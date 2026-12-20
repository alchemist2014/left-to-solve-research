#pragma once

#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <list>
#include <stdexcept>
#include <utility>
#include <vector>

namespace bridge {

using Length = std::uint64_t;
constexpr Length infinity = std::numeric_limits<Length>::max();
using Mask = std::vector<unsigned char>;
using Path = std::vector<int>;

struct Edge {
    int u, v;
    Length length;
};

struct Arc {
    int to, edge;
    Length length;
};

struct Graph {
    int n;
    std::vector<Edge> edges;
    std::vector<std::size_t> offset;
    std::vector<Arc> arcs;

    Graph(int vertices, std::vector<Edge> input)
        : n(vertices), edges(std::move(input)), offset(std::size_t(n) + 1) {
        Length sum = 0;
        for (const auto &e : edges) {
            if (e.u < 0 || e.u >= n || e.v < 0 || e.v >= n || e.length == 0)
                throw std::invalid_argument("invalid edge");
            // Leave headroom for prefix + edge + suffix and the phase cap.
            if (e.length > infinity / 4 - sum)
                throw std::invalid_argument("total edge length exceeds the graph limit");
            sum += e.length;
            ++offset[e.u + 1];
            if (e.u != e.v) ++offset[e.v + 1];
        }
        for (int v = 0; v < n; ++v) offset[v + 1] += offset[v];
        arcs.resize(offset.back());
        auto next = offset;
        // Keep physical edge order at both ends and insert a loop only once.
        for (int id = 0; id < int(edges.size()); ++id) {
            auto [u, v, length] = edges[id];
            arcs[next[u]++] = {v, id, length};
            if (u != v) arcs[next[v]++] = {u, id, length};
        }
    }

    int other(int id, int vertex) const {
        const auto &e = edges.at(id);
        if (e.u == vertex) return e.v;
        if (e.v == vertex) return e.u;
        throw std::logic_error("nonincident traversal");
    }
};

// A resumable Dijkstra tree. Only labels at or below an exhausted cutoff,
// or the requested settled stop and its ancestors, may be used by a caller.
class Labels {
    using Pair = std::pair<Length, int>;
    std::vector<Pair> heap;

public:
    int root;
    std::vector<Length> dist;
    std::vector<int> via, order;

    Labels(int n, int start) : root(start), dist(n, infinity), via(n, -1) {
        order.reserve(n);
        dist[root] = 0;
        heap.emplace_back(0, root);
    }

    template<class Allowed>
    void extend(const Graph &g, Length cutoff, int stop, Allowed allowed) {
        if (heap.empty()) return;
        // Every finite unsettled label has a matching heap entry. A smaller
        // pair than the current minimum must already have settled.
        if (stop >= 0 && Pair{dist[stop], stop} < heap.front()) return;
        std::greater<Pair> compare;
        while (!heap.empty() && heap.front().first <= cutoff) {
            std::pop_heap(heap.begin(), heap.end(), compare);
            auto [d, u] = heap.back();
            heap.pop_back();
            if (dist[u] != d) continue;
            order.push_back(u);
            for (auto i = g.offset[u]; i < g.offset[u + 1]; ++i) {
                const auto &a = g.arcs[i];
                Length next = d + a.length;
                if (next >= dist[a.to] || !allowed(a.edge)) continue;
                dist[a.to] = next;
                via[a.to] = a.edge;
                heap.emplace_back(next, a.to);
                std::push_heap(heap.begin(), heap.end(), compare);
            }
            // Relax the last vertex too so later requests can resume the tree.
            if (u == stop) return;
        }
    }

    Path up(const Graph &g, int v) const {
        Path path;
        while (v != root) {
            int edge = via[v];
            if (edge < 0) throw std::logic_error("missing distance label");
            path.push_back(edge);
            v = g.other(edge, v);
        }
        return path;
    }
};

// Cache trees by root and sorted observed failures only. Each trial draws
// its own choices and submits every attempted traversal to its own world.
class TreeCache {
    struct Item {
        std::vector<int> observed;
        Labels labels;
    };

    const Graph &g;
    std::list<Item> recent;
    std::size_t limit;

public:
    explicit TreeCache(const Graph &graph) : g(graph) {
        // Keep at least two trees so a head and a tail can coexist.
        std::size_t bytes = g.n * (sizeof(Length) + 2 * sizeof(int));
        limit = std::clamp<std::size_t>((128u << 20) / bytes, 2, 256);
    }

    const Labels &get(int root, const std::vector<int> &observed, const Mask &known,
                      Length cutoff, int stop = -1) {
        auto it = std::find_if(recent.begin(), recent.end(), [&](const Item &item) {
            return item.labels.root == root && item.observed == observed;
        });
        if (it == recent.end()) {
            if (recent.size() == limit) recent.pop_back();
            recent.push_front({observed, Labels(g.n, root)});
        } else {
            recent.splice(recent.begin(), recent, it);
        }
        Labels &labels = recent.front().labels;
        labels.extend(g, cutoff, stop, [&](int e) { return !known[e]; });
        return labels;
    }
};

}  // namespace bridge
