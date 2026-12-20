// Check the exported chain map against the unmodified physical segments.
#pragma once
#include "interval.hpp"
#include "../deadline_audit/io.hpp"
#include <numeric>

namespace interval_audit {
struct RawEdge { int u, v; bool forward, backward; };

struct Components {
    std::vector<int> ids;
    explicit Components(int n) : ids(n) { std::iota(ids.begin(), ids.end(), 0); }
    int find(int x) {
        while (ids[x] != x) {
            ids[x] = ids[ids[x]];
            x = ids[x];
        }
        return x;
    }
    void join(int a, int b) { ids[find(a)] = find(b); }
};

inline std::vector<Dist> validate_map(const Dataset& data, const char* vertices_file,
                                      const char* raw_file) {
    const auto& graph = data.graph;
    std::ifstream labels(vertices_file);
    auto vertices = read_list<int>(labels, graph.n);
    end_of_input(labels);
    std::vector<bool> claimed(data.raw_n);
    for (int v : vertices) {
        require(v >= 0 && v < data.raw_n && !claimed[v], "invalid retained vertex");
        claimed[v] = true;
    }
    for (auto [k,v] : data.site)
        require(vertices[v] == data.original.at(k), "wrong site correspondence");
    std::ifstream input(raw_file);
    int n, m;
    require(bool(input >> n >> m) && n == data.raw_n && m == data.raw_m, "wrong raw dimensions");
    std::vector<RawEdge> raw(m);
    std::vector<Dist> cm(m);
    Dist sum = 0;
    for (int i = 0; i < m; ++i) {
        int u, v, f, b;
        require(bool(input >> u >> v >> cm[i] >> f >> b) &&
                u >= 0 && v >= 0 && u < n && v < n && cm[i] > 0 && cm[i] <= INF / 64 - sum &&
                (f == 0 || f == 1) && (b == 0 || b == 1), "invalid raw segment");
        raw[i] = {u, v, bool(f), bool(b)};
        sum += cm[i];
    }
    end_of_input(input);
    std::vector<bool> used(m);
    int next_arc = 0;
    Dist retained = 0;
    for (int e = 0; e < int(graph.edges.size()); ++e) {
        const Edge& edge = graph.edges[e];
        int x = vertices[edge.u];
        Dist length = 0;
        bool forward = true, backward = true;
        for (size_t k = 0; k < edge.ids.size(); ++k) {
            int id = edge.ids[k];
            const auto& link = raw[id];
            require(!used[id] && link.u != link.v && (x == link.u || x == link.v),
                    "repeated or disconnected segment");
            used[id] = true;
            forward &= x == link.u ? link.forward : link.backward;
            backward &= x == link.u ? link.backward : link.forward;
            x = x == link.u ? link.v : link.u;
            if (k + 1 < edge.ids.size()) {
                require(!claimed[x], "repeated or retained interior vertex");
                claimed[x] = true;
            }
            length += cm[id];
        }
        require(x == vertices[edge.v], "wrong raw endpoint");
        retained += length;
        for (int u : {edge.u, edge.v}) {
            if (!(u == edge.u ? forward : backward)) continue;
            const auto& arc = graph.arcs.at(next_arc++);
            require(arc.edge == e && arc.from == u && arc.w == length, "raw direction or length");
            Dist distance = 0;
            size_t count = 0;
            for (size_t k = 0; k < edge.ids.size(); ++k) {
                int id = segment(edge, u, k);
                require(arc.turns.at(count++) == distance, "wrong reversal offset");
                if (!raw[id].forward || !raw[id].backward) break;
                distance += cm[id];
            }
            require(count == arc.turns.size(), "false reversal permission");
        }
    }
    require(next_arc == int(graph.arcs.size()) && retained == graph.total,
            "unexpected permitted chain or aggregate length");
    // A discarded component, even with directions ignored, must touch
    // the retained roads at most once. It cannot create a simple bypass.
    Components omitted(n);
    for (int id = 0; id < m; ++id) if (!used[id]) omitted.join(raw[id].u, raw[id].v);
    std::vector<bool> touches(n);
    for (int v = 0; v < n; ++v) if (claimed[v]) {
        int root = omitted.find(v);
        require(!touches[root], "discarded physical bypass");
        touches[root] = true;
    }
    return cm;
}
}  // namespace interval_audit
