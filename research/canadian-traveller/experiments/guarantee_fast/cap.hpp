#pragma once

#include "forecast.hpp"

#include <tuple>

namespace guaranteed {

struct CapStats {
    std::size_t searches = 0, cutoffs = 0, planned = 0;
    Index plans;
};

// All quantities except heuristic planning scores are in physical units.
// An auxiliary simple path has at most n-1 arcs, each of reduced weight
// at most twice graph total. 128 bits also cover an entire repeated walk
// and all products used by the rational caps.
class CapLabels {
    const Network &g;
    ForecastCache::Plan plain;
    std::vector<Length> memo;
    Index computed, touched;
    static constexpr Score absent = std::numeric_limits<Score>::max();
    std::vector<Score> delta;
    using Item = std::pair<Score,int>;
    std::vector<Item> heap;

    void improve(int x, Score d) {
        if (d >= delta[x]) return;
        if (delta[x] == absent) touched.push_back(x);
        delta[x] = d;
        heap.emplace_back(d,x);
        std::push_heap(heap.begin(),heap.end(),std::greater<Item>());
    }

    // A verified x -> y contributes an auxiliary arc y -> x. Finite
    // delta(y) implies finite h(y) and the arc gives finite h(x).
    void relax(int x, int y, Length w) {
        if (delta[y] >= delta[x]) return;
        Score reduced = Score(w) + h(y) - h(x);
        improve(x,delta[y]+reduced);
    }

public:
    explicit CapLabels(const Network &graph)
        : g(graph), memo(g.n,infinity), delta(g.n,absent) {}

    void reset(int s, int t, ForecastCache::Plan tree) {
        plain = tree;
        for (int x : computed) memo[x] = infinity;
        computed.clear();
        computed.push_back(t);
        memo[t] = 0;
        for (int x : touched) delta[x] = absent;
        touched.clear();
        heap.clear();
        improve(s,0);
        improve(t,0);
    }

    // Compute each requested physical distance once per optimistic graph.
    // Newly visited vertices double as a stack for the backward sums.
    Length h(int x) {
        if (memo[x] != infinity) return memo[x];
        if ((*plain.pred)[x] < 0) return infinity;
        auto first = computed.size();
        int y = x;
        while (memo[y] == infinity) {
            computed.push_back(y);
            y = g.other((*plain.pred)[y],y);
        }
        Length sum = memo[y];
        for (auto i = computed.size(); i > first;) {
            y = computed[--i];
            sum += g.links[(*plain.pred)[y]].cm;
            memo[y] = sum;
        }
        return memo[x];
    }

    void reveal(int e, unsigned char permissions) {
        const auto &link = g.links[e];
        if (permissions & 1) relax(link.u,link.v,link.cm);
        if (permissions & 2) relax(link.v,link.u,link.cm);
    }

    void expand(const Observations &known) {
        while (!heap.empty()) {
            std::pop_heap(heap.begin(),heap.end(),std::greater<Item>());
            auto [d,y] = heap.back();
            heap.pop_back();
            if (d != delta[y]) continue;
            improve((*plain.parent)[y],d);
            for (auto j = g.offset[y]; j < g.offset[y+1]; ++j) {
                const auto &a = g.adj[j];
                if (a.incoming && known[a.edge] == open)
                    relax(a.v,y,g.links[a.edge].cm);
            }
        }
    }

    bool viable(int x, Length d, Length remaining) {
        if (remaining == infinity) return (*plain.parent)[x] >= 0;
        return d <= remaining && h(x) <= remaining-d;
    }

    bool certifies(int x, Length d, Length remaining) {
        return delta[x] != absent &&
               (remaining == infinity || delta[x]+d+h(x) <= remaining);
    }
};

// One label per vertex is a heuristic under a length constraint. Compare
// its answer to the first feasible prefix of the frozen planning tree.
class CapWitness {
    const Network &g;
    static constexpr int limit = 65536;
    using Item = std::tuple<int,Length,int>;
    std::vector<Item> heap;
    Index unknowns, pred, touched, prefix;
    std::vector<Length> distance;

    void push(int x, int q, Length d, int edge) {
        if (unknowns[x] == -1) touched.push_back(x);
        unknowns[x] = q;
        distance[x] = d;
        pred[x] = edge;
        heap.emplace_back(q,d,x);
        std::push_heap(heap.begin(),heap.end(),std::greater<Item>());
    }

    int search(int v, Length remaining, CapLabels &labels, const Observations &known) {
        for (int x : touched) unknowns[x] = -1;
        touched.clear();
        heap.clear();
        push(v,0,0,-1);
        int settled = 0;
        while (!heap.empty()) {
            std::pop_heap(heap.begin(),heap.end(),std::greater<Item>());
            auto [q,d,x] = heap.back();
            heap.pop_back();
            if (q != unknowns[x] || d != distance[x]) continue;
            ++settled;
            if (labels.certifies(x,d,remaining)) return x;
            if (settled == limit) return -1;
            for (auto j = g.offset[x]; j < g.offset[x+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.outgoing || known[a.edge] == blocked) continue;
                int y = a.v;
                int nq = q + (known[a.edge] == unknown);
                Length nd = d + g.links[a.edge].cm;
                if (unknowns[y] != -1 && std::tie(nq,nd) >= std::tie(unknowns[y],distance[y]))
                    continue;
                if (labels.viable(y,nd,remaining)) push(y,nq,nd,a.edge);
            }
        }
        // Any viable label can extend along a shortest suffix to t.
        throw std::logic_error("exhausted witness search");
    }

public:
    explicit CapWitness(const Network &graph)
        : g(graph), unknowns(g.n,-1), pred(g.n), distance(g.n) {}

    const Index &find(int v, Length remaining, CapLabels &labels,
                      const Observations &known, const CachedIndex &tree, CapStats &stats) {
        ++stats.searches;
        int contact = search(v,remaining,labels,known);
        if (contact < 0) ++stats.cutoffs;
        prefix.clear();
        int x = v, q = 0;
        Length d = 0;
        while (!labels.certifies(x,d,remaining)) {
            int e = tree[x];
            if (e < 0) throw std::logic_error("missing feasible planned prefix");
            prefix.push_back(e);
            q += known[e] == unknown;
            d += g.links[e].cm;
            x = g.other(e,x);
            // Further edges can only increase this pair. Keep a search tie.
            if (contact >= 0 && std::tie(q,d) >= std::tie(unknowns[contact],distance[contact])) {
                prefix.clear();
                while (contact != v) {
                    int edge = pred[contact];
                    prefix.push_back(edge);
                    contact = g.other(edge,contact);
                }
                std::reverse(prefix.begin(),prefix.end());
                return prefix;
            }
        }
        ++stats.planned;
        return prefix;
    }
};

class CapTraveller {
    using Inspect = std::function<bool(int,bool)>;
    using Step = std::function<void(int)>;
    const Network &g;
    ForecastCache cache;
    CapLabels labels;
    CapWitness finder;
    Observations known;
    std::vector<unsigned char> permitted;
    Index seen, failed;
    bool refresh = true;
    const CachedIndex *tree = nullptr;
    Length remaining = infinity;
    CapStats counts;

    bool learn(int e, bool remote, const Inspect &inspect) {
        if (known[e] != unknown) return known[e] == open;
        seen.push_back(e);
        if (inspect(e,remote)) {
            known[e] = open;
            if (!refresh) labels.reveal(e,permitted[e]);
            return true;
        }
        known[e] = blocked;
        failed.insert(std::lower_bound(failed.begin(),failed.end(),e),e);
        refresh = true;
        return false;
    }

    bool fits(int u, int t, const CachedIndex &pred, Length limit) const {
        while (u != t) {
            int e = pred[u];
            if (e < 0 || g.links[e].cm > limit) return false;
            limit -= g.links[e].cm;
            u = g.other(e,u);
        }
        return true;
    }

    bool replan(int s, int t, int u, Score spent, int code) {
        // All lookups in this function hit the same forecast. Only that
        // forecast's pointers are used until a new closure or trip.
        auto plain = cache.get(t,failed,known,1,Pricing::plain);
        if ((*plain.parent)[s] < 0 || (*plain.parent)[u] < 0) return false;
        labels.reset(s,t,plain);
        // Distances are integral, so floor each exact allowance once.
        static constexpr int quarters[] = {0,5,6,8,12,14,8,8,8};
        remaining = infinity;
        if (code != 0) {
            Score budget = Score(quarters[code])*labels.h(s)/4;
            if (budget < spent) throw std::logic_error("distance budget exhausted");
            remaining = static_cast<Length>(budget-spent);
        }
        int twentieths = code == 6 ? 23 : code == 7 ? 27 : 25;
        Length soft = static_cast<Length>(Score(twentieths)*labels.h(u)/20);
        Length limit = std::min(soft,remaining);
        static constexpr std::pair<int,Pricing> choices[] = {
            {16,Pricing::scale16},{8,Pricing::scale8},{3,Pricing::scale3},
            {2,Pricing::scale2},{1,Pricing::plain}
        };
        for (auto [scale,price] : choices) {
            if (code == 8 && scale != 1) continue;
            auto pred = scale == 1 ? plain.pred : cache.get(t,failed,known,1,price).pred;
            if (fits(u,t,*pred,limit)) {
                tree = pred;
                counts.plans.push_back(scale);
                refresh = false;
                return true;
            }
        }
        throw std::logic_error("plain route exceeds allowance");
    }

public:
    explicit CapTraveller(const Network &graph)
        : g(graph), cache(g), labels(g), finder(g), known(g.links.size()),
          permitted(g.links.size()) {
        for (int x = 0; x < g.n; ++x) {
            for (auto j = g.offset[x]; j < g.offset[x+1]; ++j) {
                const auto &a = g.adj[j];
                if (a.outgoing) permitted[a.edge] |= g.links[a.edge].u == x ? 1 : 2;
            }
        }
    }

    const CapStats &stats() const { return counts; }

    bool run(int s, int t, int code, const Inspect &inspect, const Step &step) {
        for (int e : seen) known[e] = unknown;
        seen.clear();
        failed.clear();
        counts = CapStats{};
        refresh = true;
        Score spent = 0;
        int u = s;
        while (u != t) {
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) learn(g.adj[j].edge,false,inspect);
            if (refresh && !replan(s,t,u,spent,code)) return false;
            labels.expand(known);
            int e = (*tree)[u];
            if (e < 0 || known[e] != open) throw std::logic_error("unverified step");
            int v = g.other(e,u);
            Length w = g.links[e].cm;
            if (w > remaining) throw std::logic_error("step exceeds cap");
            Length after = remaining == infinity ? infinity : remaining-w;
            if (!labels.certifies(v,0,after)) {
                const auto &path = finder.find(v,after,labels,known,*tree,counts);
                for (int edge : path) {
                    if (!learn(edge,true,inspect)) break;
                }
                if (refresh) continue;
                labels.expand(known);
                if (!labels.certifies(v,0,after)) throw std::logic_error("invalid witness");
            }
            step(e);
            spent += w;
            remaining = after;
            u = v;
        }
        return true;
    }
};

} // namespace guaranteed
