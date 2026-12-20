// Forward price search on the frozen 250 m network. The index reader is shared.
// No reverse search, discovery optimizer or catalogue of candidate paths.
#include "experiments/shared_audit/index.hpp"

#include <functional>
#include <iostream>
#include <queue>
#include <tuple>

namespace {
using replay::Cm;
using replay::Index;
using replay::check;
using replay::integer;
using replay::number;
using std::vector;
constexpr Cm INF = std::numeric_limits<Cm>::max();
constexpr Cm SPAN = 25000;

struct Traversal {
    int arc, edge, to;
    Cm length;
    vector<Cm> back;    // Reversible prefix at each position, -1 if impossible.
    vector<int> fee;    // Minimum interval count from each position to the exit.

    Traversal(const Index& map, int id) {
        const auto& a = map.arcs[id];
        const auto& road = map.chains[a.road];
        arc = id; edge = a.road; to = a.head; length = road.length;
        int n = int(road.positions.size());
        auto link = [&](int j) {
            return road.positions[a.tail == road.u ? j : n - 1 - j];
        };
        Cm distance = 0;
        for (int j = 0; j < n; ++j) {
            back.push_back(distance);
            auto step = link(j);
            if (distance < 0 || step.permission != 3) distance = -1;
            else distance += step.length;
        }
        // Extend the report at the far end as far as possible, then repeat.
        fee.resize(n + 1);
        Cm width = 0;
        for (int j = n - 1; j >= 0; --j) {
            Cm w = link(j).length;
            bool fresh = !width || width + w > SPAN;
            fee[j] = fee[j + 1] + int(fresh);
            width = fresh ? w : width + w;
        }
    }

    int required(int u, Cm arrival, const replay::Target& goal,
                 Cm benchmark, bool directional) const {
        if (benchmark < 0) return 0;
        Cm alternative = goal.clear[u];
        if (goal.first[u] == edge) {
            alternative = goal.extra[u] < 0 ? INF : alternative + goal.extra[u];
        }
        int first = 0;
        while (first < int(back.size()) && back[first] >= 0 &&
               alternative <= 2 * benchmark - arrival - 2 * back[first]) ++first;
        return directional ? int(back.size()) - first : fee[first];
    }
};

struct Rule {
    int low = 0, high = std::numeric_limits<int>::max(), bit = 0;
};

struct Prices {
    const Index& map;
    bool directional = false;
    vector<bool> reserved;
    vector<vector<Cm>> rates;
    vector<int> touched;
    Cm records = 0, claims = 0, entries = 0, constrained = 0, discounted = 0;
    std::string tag;

    explicit Prices(const Index& g) : map(g) {}

    void start(std::istream& in, bool physical) {
        ++records;
        directional = physical;
        check(bool(in >> tag), "missing price table label");
        int size = physical ? int(map.arcs.size()) : map.m;
        reserved.assign(size, false);
        rates.clear();
        rates.resize(size);
        touched.clear();
        int n = integer(in, 0, size, "too many reservations");
        while (n--) {
            int e = integer(in, 0, size - 1, "bad reservation");
            check(!reserved[e], "duplicate reservation");
            reserved[e] = true;
        }
    }

    void set_tolls(std::istream& in) {
        for (int e : touched) rates[e].clear();
        touched.clear();
        int n = integer(in, 0, 2 * map.physical, "excessive toll list");
        entries += n;
        while (n--) {
            int e = integer(in, 0, int(rates.size()) - 1, "unknown price key");
            check(reserved[e], "unreserved price key");
            int chain = directional ? map.arcs[e].road : e;
            int last = int(map.chains[chain].positions.size()) - 1;
            int j = integer(in, 0, last, "bad position or level");
            auto& terms = rates[e];
            if (terms.empty()) touched.push_back(e);
            if (j >= int(terms.size())) terms.resize(j + 1);
            check(!terms[j], "repeated price");
            terms[j] = number(in, 1, 1000000000, "bad toll");
        }
    }
};

struct Request {
    int i, j, stage, free, mask = 0;
    Cm bound, unit;
    vector<Rule> rules;

    Request(std::istream& in, Prices& prices) : rules(prices.map.m) {
        const auto& g = prices.map;
        i = g.site(in);
        j = g.site(in);
        check(i != j, "empty trip");
        stage = integer(in, 0, 24, "bad allowance");
        bound = number(in, 1, 1000000000000000LL, "bad minimum");
        unit = number(in, 0, 1000000000, "bad default");
        free = integer(in, 0, std::min(4, stage), "bad waiver count");
        int n = integer(in, 0, 200, "too many split conditions");
        if (prices.directional) check(!n && !stage && !unit, "invalid physical price");
        ++prices.claims;
        prices.constrained += n > 0;
        prices.discounted += free > 0;
        while (n--) {
            int e = integer(in, 0, g.m - 1, "unknown chain");
            int last = int(g.chains[e].positions.size()) - 1;
            int k = integer(in, 0, last, "bad split level");
            Rule& r = rules[e];
            if (integer(in, 0, 1, "bad split answer")) {
                if (!r.bit) {
                    check(mask < 127, "too many compulsory chains");
                    r.bit = mask + 1;
                    mask |= r.bit;
                }
                r.low = std::max(r.low, k + 1);
            } else r.high = std::min(r.high, k);
            check(r.low <= r.high, "impossible split");
        }
        prices.set_tolls(in);
    }
};

// Process labels in increasing price, breaking ties by physical arrival time.
// For each vertex, exact waiver count and compulsory mask, retain each strict
// improvement in arrival time. Even compulsory tolls are monotone in time:
// an early crossing is allowed at the minimum required depth and price.
struct Search {
    using Label = std::tuple<Cm, Cm, int, int, int>;
    const Prices& prices;
    const Request& q;
    const Index& g;
    const replay::Target& goal;
    const int start, finish;
    const Cm distance;
    vector<Cm> deleted, earliest, tolls;
    std::priority_queue<Label, vector<Label>, std::greater<Label>> pending;

    Search(const Prices& p, const Request& request)
        : prices(p), q(request), g(p.map), goal(g.target[q.j]),
          start(g.vertex[q.i]), finish(g.vertex[q.j]), distance(goal.clear[start]),
          deleted(g.m, distance), earliest(g.n * (q.free + 1) * (q.mask + 1), INF) {
        for (auto [e, delta] : goal.changes[q.i])
            deleted[e] = delta < 0 ? -1 : distance + delta;
        pending.emplace(0, 0, start, 0, 0);
    }

    Cm& best(int v, int used, int mask) {
        return earliest[v + g.n * (used + (q.free + 1) * mask)];
    }

    void advance(const Traversal& a, const Label& state) {
        auto [paid, arrival, u, used, seen] = state;
        auto r = q.rules[a.edge];
        int v = a.to, mask = seen | r.bit;
        Cm end = arrival + a.length;
        if (v == start || (r.bit & seen) || goal.clear[v] < 0 ||
            end + goal.clear[v] > 2 * distance) return;
        if (!q.free && best(v, used, mask) <= end) return;
        int k = a.required(u, arrival, goal, deleted[a.edge], prices.directional);
        k = std::max(k, r.low);
        if (k > r.high || (!prices.directional && k > a.fee.front())) return;
        int key = prices.directional ? a.arc : a.edge;
        const auto& costs = prices.rates[key];
        Cm fallback = prices.reserved[key] ? 0 : q.unit;
        tolls.clear();
        for (int h = 0; h < k; ++h) {
            Cm z = h < int(costs.size()) ? costs[h] : fallback;
            paid += z;
            if (q.free) tolls.push_back(z);
        }
        if (q.free) std::sort(tolls.begin(), tolls.end(), std::greater<Cm>());
        for (int h = 0; h <= k && h + used <= q.free; ++h) {
            if (h) paid -= tolls[h - 1];
            if (paid < q.bound && best(v, used + h, mask) > end)
                pending.emplace(paid, end, v, used + h, mask);
        }
    }

    Cm verify(const vector<vector<Traversal>>& outgoing) {
        Cm labels = 0;
        while (!pending.empty()) {
            auto state = pending.top();
            pending.pop();
            auto [paid, time, u, used, seen] = state;
            Cm& previous = best(u, used, seen);
            if (previous <= time) continue;
            previous = time;
            ++labels;
            if (u != finish) {
                for (const auto& a : outgoing[u]) advance(a, state);
            } else if (seen == q.mask) {
                throw std::runtime_error("overstated price in " + prices.tag +
                    ", claim " + std::to_string(prices.claims) +
                    ", cheaper cost " + std::to_string(paid));
            }
        }
        return labels;
    }
};
} // namespace

int main(int argc, char** argv) try {
    check(argc == 2, "expected replacement index");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::ifstream source(argv[1]);
    const Index index(source);
    vector<vector<Traversal>> outgoing(index.n);
    for (int i = 0; i < int(index.arcs.size()); ++i)
        outgoing[index.arcs[i].tail].emplace_back(index, i);
    Prices prices(index);
    std::string cmd;
    Cm labels = 0;
    while (std::cin >> cmd) {
        if (cmd == "L" || cmd == "A") prices.start(std::cin, cmd == "A");
        else {
            check(cmd == "C" && prices.records, "unexpected command");
            Request q(std::cin, prices);
            labels += Search(prices, q).verify(outgoing);
        }
    }
    check(std::cin.eof() && prices.claims, "empty or truncated stream");
    std::cout << "{\"records\":" << prices.records << ",\"claims\":" << prices.claims
              << ",\"conditional\":" << prices.constrained << ",\"waivers\":" << prices.discounted
              << ",\"entries\":" << prices.entries << ",\"labels\":" << labels << "}\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
