#pragma once
#include "io.hpp"
#include "raw.hpp"

namespace audit {

inline DirectGraph load_raw(const std::string& file, const Dataset& data) {
    std::ifstream input(file);
    int n, m;
    require(bool(input >> n >> m) && n == data.raw_n && m == data.raw_m,
            "wrong raw map dimensions");
    DirectGraph graph(n);
    graph.links.reserve(m);
    for (int e = 0; e < m; ++e) {
        int u, v, f, b;
        Dist w;
        require(bool(input >> u >> v >> w >> f >> b) && (f == 0 || f == 1)
                && (b == 0 || b == 1), "bad raw segment");
        graph.add(u, v, w, f, b);
    }
    end_of_input(input);
    return graph;
}

struct Coverage {
    int worlds = 0, changed = 0, directions = 0, compared = 0, extra_changes = 0;
};

inline Coverage source_sweep(PhysicalTrip& direct, const Trip& trip, const Dataset& data) {
    // Even IDs outside the retained map are explicitly deleted at the
    // source. A deleted segment off the chosen shortest path leaves that
    // path available. This applies in particular to every discarded ID.
    const auto& raw = direct.graph;
    std::vector<int> owner(raw.links.size(), -1);
    for (size_t e = 0; e < data.graph.edges.size(); ++e)
        for (int id : data.graph.edges[e].ids) owner[id] = int(e);
    Coverage result;
    int impossible = 0;
    for (int id = 0; id < int(raw.links.size()); ++id) {
        Dist opt = direct.distance(id, direct.s);
        Dist predicted = owner[id] < 0 ? trip.direct : trip.deleted[owner[id]];
        require(opt == predicted, "all-segment source comparison failed");
        ++result.worlds;
        result.changed += opt != trip.direct;
        impossible += opt == INF;
    }
    require(impossible == trip.mandatory, "all-segment mandatory mismatch");
    return result;
}

inline void verify_tails(PhysicalTrip& direct, const Target& target,
                         const std::vector<int>& vertices, Coverage& result, bool extra) {
    const auto& raw = direct.graph;
    // For a complete target, check both travel directions separately.
    // Compare every departure represented by an allowed macro traversal.
    std::vector<bool> compared(2 * raw.links.size());
    for (size_t a = 0; a < target.graph.arcs.size(); ++a) {
        const auto& arc = target.graph.arcs[a];
        const auto& edge = target.graph.edges[arc.edge];
        int x = vertices.at(arc.from);
        Dist prefix = 0;
        bool reversible = true;
        for (size_t k = 0; k < edge.ids.size(); ++k) {
            int id = edge.ids[arc.from == edge.u ? k : edge.ids.size() - 1 - k];
            const auto& e = raw.links[id];
            int slot = 2 * id + (x == e.v);
            require(!compared[slot], "duplicate directed representation");
            compared[slot] = true;
            ++result.compared;
            require(reversible == (k < arc.turns.size()) &&
                    (!reversible || arc.turns[k] == prefix), "raw reversal offsets");
            Dist predicted = !reversible || target.recovery[a] == INF ?
                             INF : prefix + target.recovery[a];
            require(direct.distance(id, x) == predicted, "full tail comparison failed");
            reversible = reversible && e.forward && e.back;
            prefix += e.w;
            x = raw.step(x, id);
        }
        require(prefix == arc.w && x == vertices.at(arc.to), "wrong chain length or endpoint");
    }
    if (!extra) return;
    // Also evaluate permitted directions not represented by a full chain.
    // Those have no macro prediction. Check the clear shortest-path test
    // for whether a deletion changes the tail's distance.
    for (int id = 0; id < int(raw.links.size()); ++id) {
        const auto& e = raw.links[id];
        for (int reverse : {0, 1}) {
            if (!(reverse ? e.back : e.forward)) continue;
            ++result.directions;
            if (compared[2 * id + reverse]) continue;
            int x = reverse ? e.v : e.u;
            Dist d = direct.distance(id, x);
            bool unchanged = x == direct.t || direct.clear[x] == INF;
            for (auto [v, f] : raw.out[x])
                if (f != id && raw.links[f].w + direct.clear[v] == direct.clear[x])
                    unchanged = true;
            require(d >= direct.clear[x] && (d == direct.clear[x]) == unchanged,
                    "raw shortest-step invariant failed");
            result.extra_changes += !unchanged;
        }
    }
}

}  // namespace audit
