#pragma once

#include "schedule.hpp"

namespace bridge {

// false denotes a direct vertex, true denotes a bridge side. Lexicographic
// sorting puts direct vertex IDs first, then physical bridge edge IDs.
using Choice = std::pair<bool, int>;
using Reservations = std::vector<Choice>;

class Support {
    struct Frame {
        int v, edge, low;
        std::size_t next;
    };

    const Graph &g;
    int t = -1;
    Cap cap{};
    Mask member;
    std::vector<int> certificate, upstream, tin, end, block;
    std::vector<int> order, prefix, bridges, entries, used;
    std::vector<Frame> dfs;
    std::vector<Reservations> options;

    void discover(int v, int edge) {
        tin[v] = int(order.size());
        order.push_back(v);
        prefix.push_back(prefix.back() + (certificate[v] >= 0));
        dfs.push_back({v, edge, tin[v], g.offset[v]});
    }

    void decompose() {
        order.clear();
        prefix.assign(1, 0);
        discover(t, -1);
        while (!dfs.empty()) {
            Frame &frame = dfs.back();
            int u = frame.v;
            if (frame.next < g.offset[u + 1]) {
                const auto &a = g.arcs[frame.next++];
                if (!member[a.edge] || a.edge == frame.edge) continue;
                if (tin[a.to] < 0) discover(a.to, a.edge);
                else frame.low = std::min(frame.low, tin[a.to]);
                continue;
            }
            end[u] = int(order.size());
            int edge = frame.edge, low = frame.low;
            dfs.pop_back();
            if (u == t) continue;
            Frame &parent = dfs.back();
            if (low > tin[parent.v]) {
                upstream[edge] = u;
                bridges.push_back(edge);
                block[u] = u;
            } else {
                block[u] = parent.v;
            }
            parent.low = std::min(parent.low, low);
        }
        // Parents come first in preorder, so a single pass propagates the
        // top vertex of each block down the nonbridge tree edges.
        block[t] = t;
        for (int u : order) block[u] = block[block[u]];
    }

    bool live(int edge) const {
        int v = upstream[edge];
        return v >= 0 && prefix[end[v]] != prefix[tin[v]];
    }

    void add(int root, Choice choice) {
        if (options[root].empty()) used.push_back(root);
        options[root].push_back(choice);
    }

public:
    explicit Support(const Graph &graph)
        : g(graph), member(g.edges.size()), certificate(g.n, -1), upstream(g.edges.size(), -1),
          tin(g.n), end(g.n), block(g.n), options(g.n) {}

    bool build(const Labels &head, const Labels &tail, const Mask &known, Cap bounds) {
        t = tail.root;
        cap = bounds;
        for (int e : bridges) upstream[e] = -1;
        for (int v : entries) certificate[v] = -1;
        bridges.clear();
        entries.clear();
        std::fill(member.begin(), member.end(), 0);
        // Compute both the terminal support and entry certificates while
        // scanning the settled target ball. Equal costs keep the first ID.
        for (int x : tail.order) {
            Length after = tail.dist[x];
            if (after > cap.q) break;
            tin[x] = -1;
            Length best = infinity;
            for (auto i = g.offset[x]; i < g.offset[x + 1]; ++i) {
                const auto &a = g.arcs[i];
                if (known[a.edge]) continue;
                if (after + a.length <= cap.q) member[a.edge] = 1;
                Length before = head.dist[a.to];
                if (before > cap.before) continue;
                Length cost = before + a.length;
                if (cost + after <= cap.limit && cost < best) {
                    certificate[x] = a.edge;
                    best = cost;
                }
            }
            if (certificate[x] >= 0) entries.push_back(x);
        }
        if (entries.empty()) return false;
        decompose();
        return true;
    }

    bool bridge(int edge) const { return upstream[edge] >= 0; }
    int gate(int edge) const { return g.other(edge, upstream[edge]); }

    int choose(Reservations &stack, SplitMix64 &rng) {
        int root = t;
        while (!stack.empty()) {
            auto [side, value] = stack.back();
            if (!side && certificate[value] >= 0) return value;
            if (side && live(value)) {
                root = upstream[value];
                break;
            }
            stack.pop_back();
        }
        for (int r : used) options[r].clear();
        used.clear();
        for (int x : entries) add(block[x], {false, x});
        for (int e : bridges) {
            if (live(e)) add(block[gate(e)], {true, e});
        }
        while (true) {
            auto &row = options[root];
            std::sort(row.begin(), row.end());
            auto chosen = row[rng.choose(row.size())];
            stack.push_back(chosen);
            if (!chosen.first) return chosen.second;
            root = upstream[chosen.second];
        }
    }

    std::pair<Path, Path> plan(int x, const Labels &head, const Labels &tail) const {
        Path suffix = tail.up(g, x);
        int y = -1, v = x;
        std::size_t cut = 0;
        for (std::size_t i = 0; i < suffix.size(); ++i) {
            int e = suffix[i];
            int w = g.other(e, v);
            if (bridge(e)) {
                if (head.dist[v] <= cap.before) { y = v; cut = i; }
                if (head.dist[w] <= cap.before) { y = w; cut = i + 1; }
            }
            v = w;
        }
        int e = certificate[x];
        Path first = head.up(g, y >= 0 ? y : g.other(e, x));
        std::reverse(first.begin(), first.end());
        if (y < 0) first.push_back(e);
        suffix.erase(suffix.begin(), suffix.begin() + cut);
        return {std::move(first), std::move(suffix)};
    }

    bool prefix_trial(int e, int x) const {
        if (!member[e] || bridge(e)) return false;
        int b = block[g.edges[e].u];
        return tin[b] <= tin[x] && tin[x] < end[b];
    }

    Path detour(int y, int failed) const {
        if (!member[failed] || bridge(failed))
            throw std::logic_error("expected a failed nonbridge");
        Labels route(g.n, t);
        route.extend(g, 2 * cap.q, y, [&](int e) { return member[e] && e != failed; });
        if (route.dist[y] > 2 * cap.q) throw std::logic_error("detour outside old support");
        return route.up(g, y);
    }
};

}  // namespace bridge
