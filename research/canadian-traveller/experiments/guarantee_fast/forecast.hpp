#pragma once

#include "../advance_fast/compact.hpp"

#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <functional>
#include <list>
#include <queue>

namespace guaranteed {

using directed::CachedIndex;
using directed::Index;
using directed::Length;
using directed::Network;
using directed::Observations;
using directed::blocked;
using directed::open;
using directed::unknown;

constexpr Length infinity = std::numeric_limits<Length>::max();
constexpr Length fee = 100000;

// Keep indexes 0 to 6 equal to their original --fewer wire codes.
enum class Pricing { plain, previous, flat100, flat500, scale3, scale8, scale16, scale2, count };
using Score = boost::multiprecision::uint128_t;

// Iterative Lengauer-Tarjan, adapted from advance_fast/network.hpp to
// return the immediate postdominator itself. Inside this class 0 denotes
// absence and positive integer indexes are DFS ranks on the reverse graph.
class Postdominators {
    const Network &g;
    Index rank, vertex, parent, semi, label, ancestor, idom, bucket, next, path;
    std::vector<std::uint32_t> cursor;

    int number(int t, const Observations &known) {
        std::fill(rank.begin(),rank.end(),0);
        rank[t] = 1;
        vertex[1] = t;
        cursor[1] = g.offset[t];
        int count = 1;
        for (int i = 1; i;) {
            int u = vertex[i];
            if (cursor[i] == g.offset[u+1]) {
                i = parent[i];
                continue;
            }
            const auto &a = g.adj[cursor[i]++];
            if (!a.incoming || rank[a.v] || known[a.edge] == blocked) continue;
            rank[a.v] = ++count;
            vertex[count] = a.v;
            parent[count] = i;
            cursor[count] = g.offset[a.v];
            i = count;
        }
        return count;
    }

    int best(int v) {
        int x = v;
        path.clear();
        while (ancestor[ancestor[x]]) {
            path.push_back(x);
            x = ancestor[x];
        }
        for (auto it = path.rbegin(); it != path.rend(); ++it) {
            x = *it;
            int a = ancestor[x];
            if (semi[label[a]] < semi[label[x]]) label[x] = label[a];
            ancestor[x] = ancestor[a];
        }
        return label[v];
    }

public:
    explicit Postdominators(const Network &graph)
        : g(graph), rank(g.n), vertex(g.n+1), parent(g.n+1), semi(g.n+1),
          label(g.n+1), ancestor(g.n+1), idom(g.n+1), bucket(g.n+1),
          next(g.n+1), cursor(g.n+1) {}

    Index build(int t, const Observations &known) {
        int count = number(t,known);
        for (int i = 1; i <= count; ++i) {
            label[i] = semi[i] = i;
            ancestor[i] = bucket[i] = 0;
        }
        for (int w = count; w >= 2; --w) {
            int u = vertex[w];
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.outgoing || !rank[a.v] || known[a.edge] == blocked) continue;
                semi[w] = std::min(semi[w],semi[best(rank[a.v])]);
            }
            next[w] = bucket[semi[w]];
            bucket[semi[w]] = w;
            int p = parent[w];
            ancestor[w] = p;
            for (int v = bucket[p]; v; v = next[v]) {
                int x = best(v);
                idom[v] = semi[x] < semi[v] ? x : p;
            }
            bucket[p] = 0;
        }
        Index result(g.n,-1);
        result[t] = t;
        for (int i = 2; i <= count; ++i) {
            if (idom[i] != semi[i]) idom[i] = idom[idom[i]];
            result[vertex[i]] = vertex[idom[i]];
        }
        return result;
    }
};

struct Forecast {
    Index failed;
    CachedIndex parent;
    std::array<CachedIndex,static_cast<std::size_t>(Pricing::count)> trees;

    std::size_t bytes() const {
        std::size_t total = sizeof(int)*failed.capacity() + parent.bytes();
        for (const auto &tree : trees) total += tree.bytes();
        return total;
    }
};

// Retain clear-map arrays until their dependent compressed arrays are
// discarded. The optimistic graph depends only on t and observed failures.
// In particular, no mark, query answer or surprise closure carries between
// independent trips.
class ForecastCache {
    const Network &g;
    Postdominators dominators;
    int target = -1;
    Forecast clear;
    std::list<Forecast> recent;
    std::size_t memory = 0;

    Forecast &lookup(int t, const Index &failed) {
        if (target != t) {
            recent.clear();
            clear = Forecast{};
            target = t;
            memory = 0;
        }
        if (failed.empty()) return clear;
        auto it = std::find_if(recent.begin(),recent.end(),
                               [&](const Forecast &f) { return f.failed == failed; });
        if (it == recent.end()) {
            recent.emplace_front();
            recent.front().failed = failed;
            memory += recent.front().bytes();
        } else {
            recent.splice(recent.begin(),recent,it);
        }
        return recent.front();
    }

    Index tree(const Observations &known, const CachedIndex &parent, Pricing pricing) const {
        using Item = std::pair<Score,int>;
        std::priority_queue<Item,std::vector<Item>,std::greater<Item>> queue;
        std::vector<Score> distance(g.n,std::numeric_limits<Score>::max());
        Index pred(g.n,-1);
        distance[target] = 0;
        queue.emplace(0,target);
        while (!queue.empty()) {
            auto [d,y] = queue.top();
            queue.pop();
            if (distance[y] != d) continue;
            for (auto j = g.offset[y]; j < g.offset[y+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.incoming || known[a.edge] == blocked) continue;
                int x = a.v;
                // The head y permits a return only on this same link.
                // Widen before scaling. Even a simple settled path plus
                // one arc costs at most 32*graph total + n fees.
                Score w = g.links[a.edge].cm;
                if (!a.outgoing) {
                    switch (pricing) {
                    case Pricing::plain: break;
                    case Pricing::previous: if (parent[x] != y) w += fee; break;
                    case Pricing::flat100: w += 10000; break;
                    case Pricing::flat500: w += 50000; break;
                    case Pricing::scale3: w *= 3; break;
                    case Pricing::scale8: w *= 8; break;
                    case Pricing::scale16: w *= 16; break;
                    case Pricing::scale2: w *= 2; break;
                    case Pricing::count: throw std::logic_error("invalid pricing");
                    }
                }
                Score nd = d + w;
                if (nd >= distance[x]) continue;
                pred[x] = a.edge;
                distance[x] = nd;
                queue.emplace(nd,x);
            }
        }
        return pred;
    }

public:
    explicit ForecastCache(const Network &graph) : g(graph), dominators(g) {}

    struct Plan {
        const CachedIndex *pred = nullptr;
        const CachedIndex *parent = nullptr;
    };

    Plan get(int t, const Index &failed, const Observations &known, int mode, Pricing pricing) {
        Forecast &f = lookup(t,failed);
        auto before = f.bytes();
        const Forecast *base = failed.empty() ? nullptr : &clear;
        if (mode != 0 && f.parent.empty()) {
            f.parent.store(dominators.build(t,known),base ? &base->parent : nullptr);
        }
        auto key = static_cast<std::size_t>(pricing);
        auto &pred = f.trees.at(key);
        if (pred.empty()) {
            pred.store(tree(known,f.parent,pricing),base ? &base->trees[key] : nullptr);
        }
        memory += f.bytes()-before;
        while (recent.size()>1 && (memory > (192U<<20) || recent.size()>256)) {
            memory -= recent.back().bytes();
            recent.pop_back();
        }
        return {&pred,&f.parent};
    }
};

} // namespace guaranteed
