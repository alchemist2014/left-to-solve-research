// Tiny independent oracle. Expand every chain, delete a physical segment,
// run Floyd-Warshall on the expanded graph, and enumerate simple paths.
#include "audit.hpp"
#include "price.hpp"
#include "raw.hpp"
#include <functional>
#include <iostream>
#include <numeric>
#include <random>

using namespace audit;

static void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

struct Segment { int u, v; Dist w; bool forward, backward; };

struct Fixture {
    Graph graph;
    int n;
    std::vector<Segment> raw;
    std::vector<std::vector<std::vector<Dist>>> distances;
    explicit Fixture(int vertices) : graph(vertices), n(vertices) {}

    void chain(int u, int v, const std::vector<Segment>& parts) {
        std::vector<int> ids;
        std::vector<Dist> f, b;
        Dist length = 0;
        int x = u;
        bool go = true, back = true;
        for (size_t k = 0; k < parts.size(); ++k) {
            const auto& p = parts[k];
            int y = k + 1 == parts.size() ? v : n++;
            ids.push_back(static_cast<int>(raw.size()));
            raw.push_back({x, y, p.w, p.forward, p.backward});
            x = y;
            go &= p.forward;
            back &= p.backward;
            length += p.w;
        }
        if (go) {
            Dist offset = 0;
            for (const auto& p : parts) {
                f.push_back(offset);
                if (!p.backward) break;
                offset += p.w;
            }
        }
        if (back) {
            Dist offset = 0;
            for (auto p = parts.rbegin(); p != parts.rend(); ++p) {
                b.push_back(offset);
                if (!p->forward) break;
                offset += p->w;
            }
        }
        graph.add(u, v, length, ids, f, b);
    }

    void deletion_tables() {
        for (int omit = 0; omit <= static_cast<int>(raw.size()); ++omit) {
            std::vector<std::vector<Dist>> d(n, std::vector<Dist>(n, INF));
            for (int u = 0; u < n; ++u) d[u][u] = 0;
            for (int i = 0; i < static_cast<int>(raw.size()); ++i) {
                if (i == omit) continue;
                const auto& e = raw[i];
                if (e.forward) d[e.u][e.v] = std::min(d[e.u][e.v], e.w);
                if (e.backward) d[e.v][e.u] = std::min(d[e.v][e.u], e.w);
            }
            for (int k = 0; k < n; ++k)
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        d[u][v] = std::min(d[u][v], d[u][k] + d[k][v]);
            distances.push_back(std::move(d));
        }
    }

    std::vector<int> queries(const std::vector<int>& path, int s, int t, Ratio g) {
        std::vector<int> paid;
        Dist length = 0;
        int at = s;
        for (int e : path) {
            const auto& ids = graph.edges[e].ids;
            bool forward = at == graph.edges[e].u;
            for (size_t k = 0; k < ids.size(); ++k) {
                int id = ids[forward ? k : ids.size() - 1 - k];
                const auto& arc = raw[id];
                Dist opt = distances[id][s][t], recovery = distances[id][at][t];
                if (opt < INF && (recovery == INF ||
                    (g.den && (length + recovery) * g.den > opt * g.num)))
                    paid.push_back(id);
                check(forward ? at == arc.u && arc.forward : at == arc.v && arc.backward,
                      "wrong orientation");
                at = forward ? arc.v : arc.u;
                length += arc.w;
            }
        }
        check(at == t, "wrong endpoint");
        return paid;
    }

    int verify() {
        deletion_tables();
        DirectGraph expanded(n);
        for (const auto& e : raw) expanded.add(e.u, e.v, e.w, e.forward, e.backward);
        int trials = 0;
        std::vector<int> sites(graph.n);
        std::iota(sites.begin(), sites.end(), 0);
        Reachability connectivity(expanded);
        for (int t : sites) {
            Target target(graph, t, sites);
            PhysicalTrip indexed(expanded, t, t);
            indexed.index_suffixes();
            for (size_t id = 0; id < raw.size(); ++id)
                for (int x = 0; x < n; ++x)
                    check(indexed.search_from(int(id), x) == distances[id][x][t],
                          "incorrect raw suffix shortcut");
            for (int s : sites) {
                Dist direct = distances.back()[s][t];
                if (s == t || direct == INF) continue;
                Trip trip(target, s);
                Target sparse(graph, t, {s});
                Trip sparse_trip(sparse, s);
                check(sparse.recovery == target.recovery && sparse_trip.deleted == trip.deleted,
                      "early termination changed a replacement distance");
                PhysicalTrip physical(expanded, s, t);
                check(physical.clear[s] == direct, "raw clear optimum");
                for (size_t id = 0; id < raw.size(); ++id)
                    for (int x : {s, raw[id].u, raw[id].v}) {
                        check(physical.distance(int(id), x) == distances[id][x][t],
                              "raw single deletion");
                        check(physical.search_from(int(id), x) == distances[id][x][t],
                              "raw uncached deletion");
                        check(connectivity.reachable(x, t, int(id)) == (distances[id][x][t] < INF),
                              "raw bidirectional reachability");
                    }
                for (size_t i = 0; i < graph.edges.size(); ++i) {
                    for (int id : graph.edges[i].ids)
                        check(physical.distance(id, s) == trip.deleted[i], "raw source optimum");
                }
                for (size_t j = 0; j < graph.arcs.size(); ++j) {
                    const auto& arc = graph.arcs[j];
                    const auto& edge = graph.edges[arc.edge];
                    int u = arc.from;
                    for (size_t k = 0; k < edge.ids.size(); ++k) {
                        int id = edge.ids[arc.from == edge.u ? k : edge.ids.size() - 1 - k];
                        Dist predicted = target.recovery[j] == INF || k >= arc.turns.size() ?
                                         INF : target.recovery[j] + arc.turns[k];
                        check(physical.distance(id, u) == predicted, "raw tail prediction");
                        u = expanded.step(u, id);
                    }
                }
                for (int x = 0; x < n; ++x) {
                    if (x == s || x == t || expanded.degree[x] != 2) continue;
                    std::vector<int> incident;
                    for (size_t id = 0; id < raw.size(); ++id)
                        if (raw[id].u == x || raw[id].v == x) incident.push_back(int(id));
                    check(incident.size() == 2 &&
                          distances[incident[0]][s][t] == distances[incident[1]][s][t],
                          "raw degree-two equivalence");
                }
                check(trip.direct == direct, "wrong shortest distance");
                int mandatory = 0;
                for (size_t i = 0; i < raw.size(); ++i)
                    mandatory += distances[i][s][t] == INF;
                check(trip.mandatory == mandatory, "wrong mandatory count");
                std::vector<int> path;
                std::vector<bool> seen(graph.n);
                for (Ratio g : RATIOS) {
                    Score optimum{INT_MAX, INF};
                    std::vector<Score> all;
                    std::function<void(int, Dist)> visit = [&](int u, Dist length) {
                        if (g.den && length * g.den > direct * g.num) return;
                        if (u == t) {
                            auto paid = queries(path, s, t, g);
                            auto got = trip.evaluate(path, g);
                            check(paid == got.queries && length == got.length,
                                  "mispriced witness");
                            all.emplace_back(int(paid.size()), length);
                            optimum = std::min(optimum, all.back());
                            return;
                        }
                        seen[u] = true;
                        for (int a : graph.out[u]) {
                            const auto& arc = graph.arcs[a];
                            if (seen[arc.to]) continue;
                            path.push_back(arc.edge);
                            visit(arc.to, length + arc.w);
                            path.pop_back();
                        }
                        seen[u] = false;
                    };
                    visit(s, 0);
                    check(trip.evaluate(trip.base, g).length == direct, "wrong base");
                    check(physical.solve(g) == optimum, "raw optimum or tiebreak");
                    std::vector<Score> raw_trace;
                    check(physical.solve(g, &raw_trace) == optimum, "raw frontier optimum");
                    std::vector<Score> trace;
                    check(trip.solve(g, &trace) == optimum, "wrong optimal score or tiebreak");
                    auto checked = price_sweep(trip, g, true);
                    check(checked.best == optimum && checked.trace == trace,
                          "price-first trace mismatch");
                    check(price_sweep(trip, g, false).best == optimum, "price-first optimum");
                    check(!trace.empty() && trace.front() == Score{
                            int(queries(trip.base, s, t, g).size()), direct}, "missing baseline");
                    for (auto [price, budget] : all) {
                        Score expected{INT_MAX, INF}, got{INT_MAX, INF};
                        for (auto p : all) if (p.second <= budget) expected = std::min(expected, p);
                        for (auto p : trace) if (p.second <= budget) got = std::min(got, p);
                        check(expected == got, "missing frontier point");
                        Score raw_score{INT_MAX, INF};
                        for (auto p : raw_trace)
                            if (p.second <= budget) raw_score = std::min(raw_score, p);
                        check(expected == raw_score, "missing raw frontier point");
                    }
                    ++trials;
                }
            }
        }
        return trials;
    }
};

int main() {
    const Segment both{0, 0, 1, true, true};
    const Segment one{0, 0, 1, true, false};
    Fixture hand(4);
    hand.chain(0, 1, {both, one, both});
    hand.chain(0, 1, {{0, 0, 3, true, true}});
    hand.chain(1, 2, {one, one});
    hand.chain(3, 2, {both, both});
    hand.chain(3, 1, {both, both});
    hand.chain(0, 3, {{0, 0, 1, false, false}});
    int cases = hand.verify();
    Target target(hand.graph, 1, {0, 1});
    Trip trip(target, 0);
    check(trip.base == std::vector<int>{0}, "base tie rule");
    check(trip.evaluate({0}, RATIOS[0]).queries == std::vector<int>({1, 2}),
          "wrong one-way deadline charges");
    check(trip.evaluate({0}, RATIOS[5]).queries == std::vector<int>({2}),
          "irreversible prefix loss");
    check(trip.solve(RATIOS[0]) == Score{0, 3}, "tie did not reduce checks");
    bool rejected = false;
    try { trip.evaluate({0, 1, 0}, RATIOS[7]); }
    catch (const std::exception&) { rejected = true; }
    check(rejected, "accepted cyclic witness");
    Fixture equality(2);
    equality.chain(0, 1, {both, both});
    equality.chain(0, 1, {{0, 0, 4, true, true}});
    cases += equality.verify();
    Target exact(equality.graph, 1, {0});
    Trip at_limit(exact, 0);
    check(at_limit.evaluate({0}, RATIOS[3]).queries == std::vector<int>{1},
          "accepted a missed deadline");
    check(at_limit.evaluate({0}, RATIOS[4]).queries.empty(),
          "charged for equality at the deadline");
    Fixture forced(3);
    forced.chain(0, 1, {both, one, both});
    forced.chain(1, 2, {both, one});
    cases += forced.verify();
    std::mt19937 rng(294386);
    for (int i = 0; i < 120; ++i) {
        int n = 2 + int(rng() % 6);
        Fixture f(n);
        int m = n + int(rng() % 6);
        for (int j = 0; j < m; ++j) {
            int u = j < n ? j : int(rng() % n);
            int v = j < n ? (u + 1) % n : (u + 1 + int(rng() % (n - 1))) % n;
            int count = 1 + int(rng() % 3);
            std::vector<Segment> parts;
            while (count--)
                parts.push_back({0, 0, 1 + Dist(rng() % 4),
                                 j < n || bool(rng() % 2), bool(rng() % 2)});
            f.chain(u, v, parts);
        }
        cases += f.verify();
    }
    std::cout << "Passed " << cases
              << " tiny pair/ratio cases, including every feasible simple path.\n";
}
