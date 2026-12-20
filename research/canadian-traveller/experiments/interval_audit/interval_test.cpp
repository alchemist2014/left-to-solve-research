// Independent small-case oracle. Enumerate the route, delete each raw
// segment and optimize arbitrary interval unions by a subset recurrence.
#include "interval.hpp"
#include <iostream>
#include <numeric>
#include <random>
#include <set>

using namespace interval_audit;

static int subsets(const std::vector<Dist>& w, Dist cap, int need) {
    const int n = int(w.size());
    require(n < 10, "subset test too large");
    const int count = 1 << n;
    std::vector<int> masks;
    for (int i = 0; i < n; ++i) {
        Dist d = 0;
        int mask = 0;
        for (int j = i; j < n; ++j) {
            mask |= 1 << j;
            d += w[j];
            if (i == j || !cap || d <= cap) masks.push_back(mask);
        }
    }
    std::vector<int> best(count, n + 1);
    best[0] = 0;
    for (int z = 0; z < count; ++z)
        for (int m : masks) best[z | m] = std::min(best[z | m], 1 + best[z]);
    int answer = n + 1;
    for (int z = 0; z < count; ++z)
        if ((z & need) == need) answer = std::min(answer, best[z]);
    return answer;
}

static int cover_tests() {
    int total = 0, size = 1;
    for (int n = 1; n <= 5; ++n) {
        size *= 3;
        for (int code = 0; code < size; ++code) {
            int c = code;
            std::vector<Dist> w(n);
            for (Dist& v : w) { v = 1 + c % 3; c /= 3; }
            for (int cap = 0; cap <= 6; ++cap) {
                auto fees = suffix_prices(w, cap);
                for (int k = 0; k <= n; ++k) {
                    int mask = ((1 << k) - 1) << (n - k);
                    require(fees.at(k) == subsets(w, cap, mask), "wrong suffix cover");
                    ++total;
                }
            }
        }
    }
    require(suffix_prices({7, 1, 1}, 6).back() == 2, "overlong singleton");
    return total;
}

struct Raw { int u, v; Dist w; int flags; };

struct Fixture {
    Graph graph;
    int vertices;
    std::vector<Raw> raw;
    std::vector<Dist> lengths;
    std::vector<int> sites;

    explicit Fixture(int n) : graph(n), vertices(n), sites(n) {
        std::iota(sites.begin(), sites.end(), 0);
    }

    void add(int u, int v, const std::vector<Dist>& w, std::vector<int> flags = {}) {
        if (flags.empty()) flags.assign(w.size(), 1);
        std::vector<int> ids;
        int x = u, permission = 3;
        for (size_t k = 0; k < w.size(); ++k) {
            int y = k + 1 == w.size() ? v : vertices++;
            ids.push_back(int(raw.size()));
            raw.push_back({x, y, w[k], flags[k]});
            lengths.push_back(w[k]);
            x = y;
            permission &= flags[k];
        }
        auto turns = [&](bool back) {
            std::vector<Dist> offsets;
            if (permission & (back ? 2 : 1)) {
                Dist d = 0;
                for (size_t k = 0; k < w.size(); ++k) {
                    size_t j = back ? w.size() - 1 - k : k;
                    offsets.push_back(d);
                    if (flags[j] != 3) break;
                    d += w[j];
                }
            }
            return offsets;
        };
        graph.add(u, v, std::accumulate(w.begin(), w.end(), Dist{}), ids, turns(false), turns(true));
    }

    // Bellman-Ford on the expanded graph. Each row omits one physical ID.
    std::vector<std::vector<Dist>> deletions(int t) const {
        std::vector<std::vector<Dist>> d(raw.size() + 1, std::vector<Dist>(vertices, INF));
        for (size_t omit = 0; omit < d.size(); ++omit) {
            auto& dist = d[omit];
            dist[t] = 0;
            for (int iter = 1; iter < vertices; ++iter)
                for (size_t i = 0; i < raw.size(); ++i) if (i != omit) {
                    const auto& e = raw[i];
                    if (e.flags & 1) dist[e.u] = std::min(dist[e.u], dist[e.v] + e.w);
                    if (e.flags & 2) dist[e.v] = std::min(dist[e.v], dist[e.u] + e.w);
                }
        }
        return d;
    }

    int compare() const {
        int trials = 0;
        for (int t : sites) {
            Target target(graph, t, sites);
            auto deleted = deletions(t);
            for (int s : sites) {
                Dist clear = deleted.back()[s];
                if (s == t || clear == INF) continue;
                Trip trip(target, s);
                require(trip.direct == clear, "wrong clear optimum");
                for (int cap : {0, 1, 2, 4, 6, 10}) {
                    Pricing table(graph, lengths, cap);
                    std::set<Score> attainable;
                    int floor = INT_MAX;
                    std::vector<bool> visited(graph.n);
                    std::vector<int> path;
                    std::function<void(int, Dist, int, int)> walk;
                    walk = [&](int x, Dist d, int cost, int arrival) {
                        if (x == t) {
                            floor = std::min(floor, arrival);
                            if (d <= 2 * clear) {
                                attainable.emplace(cost, d);
                                auto witness = replay(trip, table, path);
                                require(witness.length == d && witness.checks == cost,
                                        "direct deleted-segment replay failed");
                            }
                            return;
                        }
                        visited[x] = true;
                        for (int a : graph.out[x]) {
                            const auto& arc = graph.arcs[a];
                            if (visited[arc.to]) continue;
                            auto ids = graph.edges[arc.edge].ids;
                            if (x != graph.edges[arc.edge].u) std::reverse(ids.begin(), ids.end());
                            std::vector<Dist> weights;
                            int late = 0, stuck = 0, place = x;
                            Dist prefix = d;
                            for (int id : ids) {
                                int bit = 1 << int(weights.size());
                                Dist opt = deleted[id][s], tail = deleted[id][place];
                                if (opt < INF && tail == INF) stuck |= bit;
                                if (opt < INF && prefix + tail > 2 * opt) late |= bit;
                                const auto& e = raw[id];
                                weights.push_back(e.w);
                                prefix += e.w;
                                place = e.u == place ? e.v : e.u;
                            }
                            require(place == arc.to, "bad raw endpoint");
                            path.push_back(arc.edge);
                            walk(place, prefix, cost + subsets(weights, cap, late),
                                 arrival + subsets(weights, cap, stuck));
                            path.pop_back();
                        }
                        visited[x] = false;
                    };
                    walk(s, 0, 0, 0);
                    for (int extra : {0, 1, 20}) {
                        auto actual = solve(trip, table, extra);
                        std::vector<Score> expected;
                        for (auto score : attainable)
                            if (score.first <= attainable.begin()->first + extra &&
                                (expected.empty() || score.second < expected.back().second))
                                expected.push_back(score);
                        require(actual.scores == expected && actual.floor == floor,
                                "missing or incorrect independent frontier");
                        ++trials;
                    }
                }
            }
        }
        return trials;
    }

    void expect(int s, int t, Dist cap, const std::vector<Score>& expected,
                const std::vector<int>& path, const char* ordered, int surcharge = 0,
                int extra = 20) const {
        Target target(graph, t, sites);
        Trip trip(target, s);
        Pricing table(graph, lengths, cap);
        auto got = solve(trip, table, extra);
        require(got.scores == expected && got.surcharge == surcharge, "manual frontier");
        require(replay(trip, table, path).ordered == ordered, "wrong interval boundaries");
    }
};

int main() {
    int covers = cover_tests(), cases = 0;
    Fixture f(2);
    f.add(0, 1, {2, 2, 2, 4}, {3, 1, 3, 3});
    f.add(0, 1, {16}, {3});
    f.expect(0, 1, 5, {{0,16},{2,10}}, {0}, "2 3");
    f.expect(0, 1, 6, {{0,16},{1,10}}, {0}, "2,3");
    f.expect(0, 1, 0, {{0,16},{1,10}}, {0}, "2,3");
    cases += f.compare();
    Fixture rev(2);
    rev.add(0, 1, {4, 2, 2, 2}, {3, 3, 2, 3});
    rev.add(0, 1, {16}, {3});
    rev.expect(1, 0, 5, {{0,16},{2,10}}, {0}, "1 0");
    rev.expect(1, 0, 6, {{0,16},{1,10}}, {0}, "1,0");
    cases += rev.compare();
    for (int alt : {9, 10}) {
        Fixture eq(2);
        eq.add(0, 1, {5, 1, 2}, {3, 3, 3});
        eq.add(0, 1, {alt}, {3});
        eq.expect(0, 1, 2, {{0,alt},{alt == 10 ? 1 : 2,8}}, {0}, alt == 10 ? "2" : "1 2");
        cases += eq.compare();
    }
    Fixture mandatory(3);
    mandatory.add(0, 1, {2, 3, 1});
    mandatory.add(1, 2, {2, 2, 2, 4}, {3, 1, 3, 3});
    mandatory.add(1, 2, {16}, {3});
    mandatory.expect(0, 2, 6, {{0,22},{1,16}}, {0,1}, "5,6", 1);
    cases += mandatory.compare();
    Fixture split(3);
    split.add(0, 1, {1,1});
    split.add(1, 2, {1,1});
    split.add(0, 2, {7});
    split.expect(0, 2, 4, {{0,7},{2,4}}, {0,1}, "1 2,3");
    cases += split.compare();
    Fixture unsplit(2);
    unsplit.add(0, 1, {1,1,1,1});
    unsplit.add(0, 1, {7});
    unsplit.expect(0, 1, 4, {{0,7},{1,4}}, {0}, "1,2,3");
    unsplit.expect(0, 1, 2, {{0,7},{2,4}}, {0}, "1,2 3");
    cases += unsplit.compare();
    Fixture parallel(2);
    parallel.add(0, 1, {10,10});
    parallel.add(0, 1, {6,6,7});
    parallel.add(0, 1, {1,2,3,4});
    parallel.expect(0, 1, 4, {{1,20},{2,19},{3,10}}, {0}, "1");
    parallel.expect(0, 1, 4, {{1,20},{2,19}}, {1}, "3 4", 0, 1);
    parallel.expect(0, 1, 6, {{1,20},{2,10}}, {2}, "6,7 8");
    parallel.expect(0, 1, 9, {{1,10}}, {2}, "6,7,8");
    cases += parallel.compare();
    Fixture tie(2);
    tie.add(0, 1, {1,2,3,4});
    tie.add(0, 1, {3,7});
    tie.expect(0, 1, 6, {{1,10}}, {1}, "5");
    cases += tie.compare();
    Fixture large(2);
    large.add(0, 1, std::vector<Dist>(421, 1));
    large.add(0, 1, {800});
    large.expect(0, 1, 1, {{0,800}}, {1}, "");
    large.expect(0, 1, 20, {{0,800}}, {1}, "");
    large.expect(0, 1, 21, {{0,800},{20,421}}, {1}, "");
    require(suffix_prices(std::vector<Dist>(421,1), 1)[420] == 420, "byte overflow");
    // An arrival-only free route can exceed the travel deadline. This
    // forces an empty first pass even at the production allowance of 20.
    Fixture wide(2);
    wide.add(0, 1, std::vector<Dist>(26,1));
    wide.add(0, 1, {53});
    {
        Target index(wide.graph, 1, wide.sites);
        Trip trip(index, 0);
        Pricing prices(wide.graph, wide.lengths, 1);
        auto full = solve(trip, prices);
        auto zero = solve(trip, prices, 0);
        require(full.floor == 0 && full.scores == std::vector<Score>{{25,26}} &&
                full.passes == 2 && zero.scores == full.scores && zero.passes > 2,
                "failed to widen an initially empty search");
    }
    // The first pass finds the minimum, but its budget cannot yet
    // accommodate the faster route within that minimum plus four.
    Fixture expand(2);
    expand.add(0, 1, std::vector<Dist>(6,1));
    expand.add(0, 1, std::vector<Dist>(5,2));
    expand.add(0, 1, {13});
    {
        Target index(expand.graph, 1, expand.sites);
        Trip trip(index, 0);
        Pricing prices(expand.graph, expand.lengths, 1);
        auto result = solve(trip, prices, 4);
        require(result.floor == 0 && result.passes == 2 &&
                result.scores == std::vector<Score>{{4,10},{5,6}},
                "missed a faster solution in the second pass");
    }
    cases += expand.compare();
    std::mt19937 rng(32019);
    for (int repeat = 0; repeat < 75; ++repeat) {
        int n = 2 + int(rng() % 5);
        Fixture random(n);
        for (int j = 0; j < n + 4; ++j) {
            int u = j < n ? j : int(rng() % n);
            int v = j < n ? (u + 1) % n : (u + 1 + int(rng() % (n - 1))) % n;
            std::vector<int> flags;
            std::vector<Dist> weights;
            int k = 1 + int(rng() % 4);
            while (k--) {
                weights.push_back(1 + rng() % 7);
                flags.push_back(j < n ? 1 + 2 * int(rng() % 2) : int(rng() % 4));
            }
            random.add(u, v, weights, flags);
        }
        cases += random.compare();
    }
    std::cout << "PASS " << covers << " exhaustive covers and " << cases
              << " graph, trip, cap and allowance cases\n";
}
