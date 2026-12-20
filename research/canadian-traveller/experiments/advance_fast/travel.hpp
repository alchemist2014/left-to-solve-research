#pragma once

#include "compact.hpp"

#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <functional>
#include <list>
#include <queue>
#include <tuple>

namespace directed {

constexpr int fewest = -1, shortest = 0, penalty = 100000;
constexpr int quarter = -2, unit = -3, fourfold = -4;

struct Forecast {
    Index failed;
    CachedMandatory mandatory;
    std::array<CachedIndex, 6> trees;

    std::size_t bytes() const {
        auto size = sizeof(int)*failed.capacity() + mandatory.first.bytes()
                  + mandatory.following.bytes();
        for (const auto &tree : trees) size += tree.bytes();
        return size;
    }
};

class Forecasts {
    template<class Score>
    struct Item {
        Score score;
        int tolls, vertex;

        bool operator>(const Item &other) const {
            return std::tie(tolls, score, vertex) >
                   std::tie(other.tolls, other.score, other.vertex);
        }
    };

    const Network &g;
    Dominators dominators;
    int target = -1;
    Forecast clear;
    std::list<Forecast> recent;
    std::size_t memory = 0;

    Forecast &lookup(int t, const Index &failed) {
        if (target != t) {
            target = t;
            recent.clear();
            clear = Forecast{};
            memory = 0;
        }
        if (failed.empty()) return clear;
        auto it = std::find_if(recent.begin(), recent.end(),
                               [&](const Forecast &f) { return f.failed == failed; });
        if (it == recent.end()) {
            recent.emplace_front();
            recent.front().failed = failed;
            memory += recent.front().bytes();
        } else {
            recent.splice(recent.begin(), recent, it);
        }
        return recent.front();
    }

    template<class Score>
    Index tree(const Observations &known, const CachedMandatory &links, int mode) const {
        Index pred(g.n, -1);
        std::vector<Score> score(g.n, std::numeric_limits<Score>::max());
        // Lexicographic labels avoid multiplying a graph-size penalty by n.
        Index tolls;
        if (mode == fewest) tolls.assign(g.n, std::numeric_limits<int>::max());
        using Entry = Item<Score>;
        std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap;
        const unsigned base = mode == quarter ? 4 : 1;
        const unsigned extra = mode == fourfold ? 4 : mode <= quarter ? 1 : 0;
        score[target] = 0;
        if (mode == fewest) tolls[target] = 0;
        heap.push({0, 0, target});
        while (!heap.empty()) {
            auto [d, h, y] = heap.top();
            heap.pop();
            if (d != score[y] || (mode == fewest && h != tolls[y])) continue;
            for (auto j = g.offset[y]; j < g.offset[y+1]; ++j) {
                const Incident &a = g.adj[j];
                if (!a.incoming || known[a.edge] == blocked) continue;
                int x = a.v;
                // An outgoing edge mandatory at x has to be used first
                // on every simple x-to-target path.
                bool critical = mode != shortest && links.first[x] == a.edge;
                Score length = g.links[a.edge].cm;
                Score candidate = d + length * (base + (critical ? extra : 0));
                if (mode == penalty && critical) candidate += penalty;
                int count = h + int(mode == fewest && critical);
                if (mode == fewest) {
                    if (std::tie(count, candidate) >= std::tie(tolls[x], score[x])) continue;
                    tolls[x] = count;
                } else if (candidate >= score[x]) continue;
                score[x] = candidate;
                pred[x] = a.edge;
                heap.push({candidate, count, x});
            }
        }
        return pred;
    }

public:
    explicit Forecasts(const Network &graph) : g(graph), dominators(g) {}

    struct Plan {
        const CachedIndex *pred = nullptr;
        const CachedMandatory *mandatory = nullptr;
    };

    Plan get(int t, const Index &failed, const Observations &known, int mode, bool advance) {
        Forecast &f = lookup(t, failed);
        auto before = f.bytes();
        const Forecast *base = failed.empty() ? nullptr : &clear;
        if ((mode != shortest || advance) && f.mandatory.first.empty()) {
            Mandatory m = dominators.build(t, known);
            f.mandatory.first.store(std::move(m.first), base ? &base->mandatory.first : nullptr);
            f.mandatory.following.store(std::move(m.following),
                                        base ? &base->mandatory.following : nullptr);
        }
        int index = mode == shortest ? 0 : mode == penalty ? 1 : 1-mode;
        CachedIndex &pred = f.trees[index];
        if (pred.empty()) {
            // A settled simple path and one relaxation cost at most twice
            // the total link length times the largest multiplier, five.
            bool wide = mode <= quarter && g.total >= std::numeric_limits<Length>::max()/10;
            Index value = wide ? tree<boost::multiprecision::uint128_t>(known, f.mandatory, mode)
                               : tree<Length>(known, f.mandatory, mode);
            pred.store(std::move(value), base ? &base->trees[index] : nullptr);
        }
        memory += f.bytes() - before;
        // Pin the clear arrays until all dependent arrays have been discarded.
        // Always retain the current forecast, even for an unusually large graph.
        while (recent.size() > 1 && (memory > (192U << 20) || recent.size() > 256)) {
            memory -= recent.back().bytes();
            recent.pop_back();
        }
        return {&pred, &f.mandatory};
    }
};

class Traveller {
    const Network &g;
    Forecasts forecasts;
    Observations known;
    Index seen, failed;

    // The simulator exposes incident observations, optional individual
    // remote observations, and open moves. The policy has no hidden set.
    using Inspect = std::function<bool(int, bool)>;
    using Step = std::function<void(int)>;

    bool learn(int edge, bool remote, const Inspect &inspect) {
        if (known[edge] != unknown) return false;
        seen.push_back(edge);
        if (inspect(edge, remote)) {
            known[edge] = open;
            return false;
        }
        known[edge] = blocked;
        failed.insert(std::lower_bound(failed.begin(), failed.end(), edge), edge);
        return true;
    }

    bool check_ahead(const CachedMandatory &m, int pos, int edge, int v, const Inspect &inspect) {
        // The chains share their common dominator suffix. Among links
        // mandatory at pos, only the traversed link can be absent at v.
        int stop = m.first[pos] == edge ? m.following[edge] : m.first[pos];
        for (int e = m.first[v]; e != stop; e = m.following[e]) {
            if (e < 0) throw std::logic_error("inconsistent mandatory suffix");
            if (learn(e, true, inspect)) return true;
        }
        return false;
    }

public:
    explicit Traveller(const Network &graph) : g(graph), forecasts(g), known(g.links.size()) {}

    bool travel(int source, int target, std::uint64_t k, int mode, bool advance,
                const Inspect &inspect, const Step &step) {
        for (int edge : seen) known[edge] = unknown;
        seen.clear();
        failed.clear();
        int pos = source;
        Forecasts::Plan plan;
        bool refresh = true;
        while (pos != target) {
            for (auto j = g.offset[pos]; j < g.offset[pos+1]; ++j) {
                if (learn(g.adj[j].edge, false, inspect)) refresh = true;
            }
            if (failed.size() > k) throw std::invalid_argument("failure bound exceeded");
            bool complete = failed.size() == k;
            if (refresh) {
                plan = forecasts.get(target, failed, known, complete ? shortest : mode,
                                     advance && !complete);
                refresh = false;
            }
            int edge = (*plan.pred)[pos];
            if (edge < 0) return false;
            int v = g.other(edge, pos);
            if (advance && !complete && check_ahead(*plan.mandatory, pos, edge, v, inspect)) {
                refresh = true;
                continue;
            }
            if (known[edge] != open) throw std::logic_error("unverified move");
            step(edge);
            pos = v;
        }
        return true;
    }
};

}  // namespace directed
