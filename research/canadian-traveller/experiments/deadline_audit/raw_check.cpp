#include "raw_io.hpp"
#include <set>

using namespace audit;

static void replay(const Dataset& data, const DirectGraph& raw,
                   const Row& row, std::ostream& csv,
                   const std::vector<int>& vertices, bool all_tails) {
    int s = data.original.at(row.s), t = data.original.at(row.t);
    PhysicalTrip direct(raw, s, t);
    require(direct.clear[s] == row.opt, "raw clear distance mismatch");
    // The macro index supplies predictions for comparison only. All
    // optimal prices and tail distances below come from explicit searches
    // in raw.txt, retaining its original IDs, parallel arcs and directions.
    Target index(data.graph, data.site.at(row.t), data.terminals);
    Trip trip(index, data.site.at(row.s));
    std::set<std::pair<int, int>> tails;
    std::set<int> mandatory, segments;
    int traps = 0, mixed_losses = 0, mixed_prefixes = 0;
    for (const auto* group : {&row.base, &row.best}) {
        for (size_t i = 0; i < RATIOS.size(); ++i) {
            const Witness& witness = group->at(i);
            int x = s, u = trip.s;
            std::vector<int> expanded;
            for (int e : witness.path) {
                int a = data.graph.departure(u, e);
                const Arc& arc = data.graph.arcs[a];
                const Edge& edge = data.graph.edges[e];
                size_t count = edge.ids.size();
                for (size_t k = 0; k < count; ++k) {
                    int id = edge.ids[u == edge.u ? k : count - 1 - k];
                    Dist opt = direct.distance(id, s);
                    Dist recovery = direct.distance(id, x);
                    Dist prediction = k >= arc.turns.size() || index.recovery[a] == INF ?
                                      INF : index.recovery[a] + arc.turns[k];
                    require(opt == trip.deleted[e], "raw failure optimum mismatch");
                    require(recovery == prediction, "raw tail recovery mismatch");
                    expanded.push_back(id);
                    segments.insert(id);
                    if (opt == INF) mandatory.insert(id);
                    if (tails.emplace(id, x).second) {
                        bool mixed = arc.turns.size() > 1 && arc.turns.size() < count;
                        bool trapped = opt < INF && recovery == INF;
                        traps += trapped;
                        mixed_losses += mixed && trapped && k >= arc.turns.size();
                        mixed_prefixes += mixed && k < arc.turns.size() && recovery < INF;
                        csv << row.s << ',' << row.t << ',' << id << ',' << x << ','
                            << (opt < INF ? opt : -1) << ',' << (recovery < INF ? recovery : -1)
                            << ',' << e << ',' << k << ',' << arc.turns.size() << ',' << count
                            << '\n';
                    }
                    x = raw.step(x, id);
                }
                u = arc.to;
            }
            require(x == t && u == trip.target.t, "endpoint mismatch");
            witness.verify(direct.evaluate(expanded, RATIOS[i]));
        }
    }
    require(int(mandatory.size()) == row.mandatory, "wrong raw mandatory count");
    require(int(segments.size()) == direct.failures, "incomplete explicit deletion set");
    int witness_searches = direct.searches;
    for (size_t i = 0; i < RATIOS.size(); ++i) {
        auto optimum = direct.solve(RATIOS[i]);
        require(optimum == Score{row.best[i].checks, row.best[i].length},
                "raw exact price or tiebreak mismatch");
    }
    int solver_deletions = direct.failures, solver_searches = direct.searches;
    auto solver_settled = direct.settled;
    auto solver_labels = direct.labels;
    std::vector<Score> raw_points, macro_points;
    direct.solve(RATIOS[5], &raw_points);
    trip.solve(RATIOS[5], &macro_points);
    std::reverse(raw_points.begin(), raw_points.end());
    if (macro_points.size() > 1 && macro_points[0].second == macro_points[1].second)
        macro_points.erase(macro_points.begin());
    require(raw_points == macro_points, "raw and aggregate budget frontiers disagree");
    auto full = source_sweep(direct, trip, data);
    if (all_tails) verify_tails(direct, trip.target, vertices, full, true);
    std::cout << "{\"s\":" << row.s << ",\"t\":" << row.t << ",\"clear\":" << direct.clear[s]
              << ",\"witness_ids\":" << segments.size() << ",\"witness_tails\":" << tails.size()
              << ",\"witness_searches\":" << witness_searches
              << ",\"mandatory\":" << mandatory.size() << ",\"unrecoverable\":" << traps
              << ",\"mixed_prefixes\":" << mixed_prefixes << ",\"mixed_losses\":" << mixed_losses
              << ",\"deletions\":" << solver_deletions << ",\"searches\":" << solver_searches
              << ",\"settled\":" << solver_settled
              << ",\"source_worlds\":" << full.worlds
              << ",\"source_changes\":" << full.changed
              << ",\"all_directions\":" << full.directions
              << ",\"macro_directions\":" << full.compared
              << ",\"other_changes\":" << full.extra_changes
              << ",\"total_searches\":" << direct.searches
              << ",\"total_settled\":" << direct.settled << ",\"labels\":" << solver_labels
              << ",\"arrival_checks\":" << row.best.back().checks
              << ",\"frontier_labels\":" << direct.labels - solver_labels
              << ",\"frontier_count\":" << raw_points.size() << ",\"frontier\":[";
    for (size_t i = 0; i < raw_points.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '[' << raw_points[i].first << ',' << raw_points[i].second << ']';
    }
    std::cout << "]}" << std::endl;
}

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        require(argc == 5, "usage: raw_check map raw.txt sample.csv vertices < sample-records");
        Dataset data(argv[1]);
        DirectGraph raw = load_raw(argv[2], data);
        std::ifstream mapping(argv[4]);
        auto vertices = read_list<int>(mapping, data.graph.n);
        end_of_input(mapping);
        for (int vertex : vertices) require(vertex >= 0 && vertex < raw.n, "bad raw vertex");
        for (auto [key, vertex] : data.site)
            require(vertices[vertex] == data.original.at(key), "bad site correspondence");
        std::ofstream csv(argv[3]);
        csv << "s,t,id,tail,source_distance,tail_distance,chain,index,turns,count\n";
        int cases;
        require(bool(std::cin >> cases) && cases > 0, "missing raw sample");
        for (int i = 0; i < cases; ++i) replay(data, raw, Row(std::cin, data), csv, vertices, i == 0);
        end_of_input(std::cin);
        csv.close();
        require(bool(csv), "could not write raw sample");
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
