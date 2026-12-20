// Supplementary sample. Use the chains only to decode archived paths.
// All deletion distances come from searches on uncontracted raw.txt.
#include "../deadline_audit/raw_io.hpp"

using namespace audit;

static void describe(const Dataset& data, const DirectGraph& raw, int source, int target,
                     PhysicalTrip& trip, int count) {
    const auto& graph = data.graph;
    const auto direct = trip.clear[trip.s];
    require(direct < INF, "unreachable raw source");
    std::cout << "{\"s\":" << source << ",\"t\":" << target
              << ",\"opt\":" << direct << ",\"paths\":[";
    for (int i = 0; i < count; ++i) {
        int n;
        require(bool(std::cin >> n) && n > 0 && n < graph.n, "bad route size");
        auto route = read_list<int>(std::cin, n);
        int u = data.site.at(source), x = trip.s;
        int excluded = 0, steps = 0, losses = 0, equality = 0;
        Dist prefix = 0;
        std::vector<bool> seen(raw.n);
        seen[x] = true;
        if (i) std::cout << ',';
        std::cout << "{\"late\":[";
        int suffixes = 0;
        for (int e : route) {
            int a = graph.departure(u, e);
            const auto& chain = graph.edges[e];
            bool started = false;
            int reversible = 0;
            for (size_t j = 0; j < chain.ids.size(); ++j) {
                int id = chain.ids[u == chain.u ? j : chain.ids.size()-1-j];
                const auto& link = raw.links[id];
                int y = raw.step(x, id);
                require(!seen[y], "cycle in expanded raw witness");
                seen[y] = true;
                ++steps;
                Dist opt = trip.distance(id, trip.s);
                Dist tail = trip.distance(id, x);
                if (opt == INF) ++excluded;
                else if (tail < INF && prefix + tail == 2 * opt) ++equality;
                if (opt < INF && (tail == INF || prefix + tail > 2 * opt)) {
                    if (tail == INF && reversible > 0 && size_t(reversible) < j) ++losses;
                    if (started) std::cout << ',';
                    else {
                        if (suffixes++) std::cout << ',';
                        std::cout << '[';
                    }
                    started = true;
                    std::cout << '[' << id << ',' << link.w << ']';
                } else require(!started, "required positions fail suffix test");
                if (size_t(reversible) == j && link.forward && link.back) ++reversible;
                x = y;
                prefix += link.w;
            }
            if (started) std::cout << ']';
            u = graph.arcs[a].to;
        }
        require(u == data.site.at(target) && x == trip.t && prefix <= 2 * direct,
                "wrong endpoint or clear cap");
        std::cout << "],\"length\":" << prefix << ",\"traversals\":" << steps
                  << ",\"mandatory\":" << excluded << ",\"mixed_losses\":" << losses
                  << ",\"deadline_equal\":" << equality << '}';
    }
    std::cout << "],\"distinct_ids\":" << trip.failures << ",\"searches\":"
              << trip.searches << "}\n";
}

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        require(argc == 3, "usage: direct map.txt raw.txt");
        Dataset data(argv[1]);
        DirectGraph raw = load_raw(argv[2], data);
        int cases;
        require(bool(std::cin >> cases) && cases > 0 && cases <= 3660, "bad number of trips");
        for (int i = 0; i < cases; ++i) {
            int s, t, count;
            require(bool(std::cin >> s >> t >> count) && s != t && count > 0 && count <= 84,
                    "bad raw trip");
            PhysicalTrip trip(raw, data.original.at(s), data.original.at(t));
            describe(data, raw, s, t, trip, count);
        }
        end_of_input(std::cin);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
