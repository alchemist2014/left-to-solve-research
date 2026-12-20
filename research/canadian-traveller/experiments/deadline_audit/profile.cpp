// Check all distances needed by the original-segment optimization, even
// for departures off the archived routes. No archive rows are read.
#include "raw_io.hpp"
#include <chrono>

using namespace audit;

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    try {
        require(argc == 5 || (argc == 6 && std::string(argv[5]) == "--explicit"),
                "usage: profile map raw.txt vertices target-key [--explicit]");
        bool group = argc == 5;
        Dataset data(argv[1]);
        DirectGraph raw = load_raw(argv[2], data);
        std::ifstream mapping(argv[3]);
        auto vertices = read_list<int>(mapping, data.graph.n);
        end_of_input(mapping);
        for (int x : vertices) require(x >= 0 && x < raw.n, "bad original vertex");
        for (auto [key, vertex] : data.site)
            require(vertices[vertex] == data.original.at(key), "different site correspondence");
        int target = std::stoi(argv[4]), t = data.original.at(target);
        // Fix the target. Uncached raw searches below start at each
        // actual source. The endpoint cache is used only for tail checks.
        PhysicalTrip direct(raw, t, t);
        direct.index_suffixes();
        Target index(data.graph, data.site.at(target), data.terminals);
        for (int u = 0; u < data.graph.n; ++u)
            require(direct.clear[vertices[u]] == index.clear[u], "different clear suffix");
        Reachability connectivity(raw);
        int pairs = 0, cases = 0, changes = 0, impossible = 0;
        int grouped = 0, connectivity_calls = 0;
        Dist clear = 0;
        using Clock = std::chrono::steady_clock;
        auto start = Clock::now();
        for (auto [key, source] : data.site) {
            if (key == target) continue;
            ++pairs;
            int s = vertices[source], x = s, u = source, forced = 0;
            Trip trip(index, source);
            Dist length = 0, previous_distance = -1;
            int previous_id = -1;
            for (int e : trip.base) {
                int a = data.graph.departure(u, e);
                const auto& arc = data.graph.arcs[a];
                const auto& edge = data.graph.edges[e];
                for (size_t k = 0; k < edge.ids.size(); ++k) {
                    int id = edge.ids[u == edge.u ? k : edge.ids.size() - 1 - k];
                    ++cases;
                    // At a degree-two interior of the unmodified raw graph
                    // a simple route uses either both incident IDs or neither.
                    // Count every physical incidence, even a forbidden one.
                    // This test does not use the contraction's split points.
                    if (group && x != s && x != t && raw.degree[x] == 2) {
                        require(previous_id >= 0 && previous_id != id &&
                                previous_distance == trip.deleted[e], "raw degree-two mismatch");
                        ++grouped;
                    } else if (trip.deleted[e] == INF) {
                        require(!connectivity.reachable(s, t, id), "false mandatory segment");
                        ++connectivity_calls;
                    } else {
                        require(direct.search_from(id, s) == trip.deleted[e],
                                "wrong raw replacement distance");
                    }
                    forced += trip.deleted[e] == INF;
                    changes += trip.deleted[e] != trip.direct;
                    previous_id = id;
                    previous_distance = trip.deleted[e];
                    length += raw.links[id].w;
                    x = raw.step(x, id);
                }
                u = arc.to;
                require(x == vertices[u], "wrong original endpoint");
            }
            // Every other single deletion leaves this exact raw shortest
            // route intact. It cannot lower a shortest-path distance.
            require(x == t && length == direct.clear[s] && forced == trip.mandatory,
                    "invalid original shortest path or mandatory count");
            clear += length;
            impossible += forced;
        }
        auto middle = Clock::now();
        int astar_calls = direct.searches;
        require(astar_calls + connectivity_calls + grouped == cases, "missing source comparisons");
        auto source_states = direct.settled;
        Coverage tails;
        verify_tails(direct, index, vertices, tails, false);
        require(direct.searches == astar_calls + tails.compared,
                "missing explicit tail searches");
        auto finish = Clock::now();
        auto ms = [](auto interval) {
            return std::chrono::duration_cast<std::chrono::milliseconds>(interval).count();
        };
        std::cout << "{\"target\":" << target << ",\"pairs\":" << pairs << ",\"clear\":" << clear
                  << ",\"clear_suffixes\":" << data.graph.n << ",\"on_path\":" << cases
                  << ",\"off_path\":" << std::int64_t(pairs) * data.raw_m - cases
                  << ",\"changed\":" << changes << ",\"mandatory\":" << impossible
                  << ",\"degree_two\":" << grouped << ",\"source_astar\":" << astar_calls
                  << ",\"source_connectivity\":" << connectivity_calls
                  << ",\"directed_tails\":" << tails.compared
                  << ",\"source_states\":" << source_states
                  << ",\"tail_states\":" << direct.settled - source_states
                  << ",\"sources_ms\":" << ms(middle - start)
                  << ",\"tails_ms\":" << ms(finish - middle) << "}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
