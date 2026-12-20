#pragma once

#include "forecast.hpp"

#include <tuple>

namespace guaranteed {

// The limit counts settled vertices, including the root and target.
// Keep arrays between searches and clear only the vertices actually touched.
class Witness {
    const Network &g;
    using Item = std::tuple<int,Length,int>;
    std::vector<Item> heap;
    Index unknowns, pred, touched;
    std::vector<Length> distance;

    void push(int u, int q, Length d, int edge) {
        if (unknowns[u] == -1) touched.push_back(u);
        unknowns[u] = q;
        distance[u] = d;
        pred[u] = edge;
        heap.emplace_back(q,d,u);
        std::push_heap(heap.begin(),heap.end(),std::greater<Item>());
    }

public:
    explicit Witness(const Network &graph)
        : g(graph), unknowns(g.n,-1), pred(g.n), distance(g.n) {}

    template<class Target>
    Length find(int source, const Observations &known, Target is_target, Index &path, int limit) {
        for (int x : touched) unknowns[x] = -1;
        touched.clear();
        heap.clear();
        path.clear();
        push(source,0,0,-1);
        for (int count = 0; count < limit && !heap.empty();) {
            std::pop_heap(heap.begin(),heap.end(),std::greater<Item>());
            auto [q,d,u] = heap.back();
            heap.pop_back();
            if (q != unknowns[u] || d != distance[u]) continue;
            ++count;
            if (is_target(u)) {
                while (u != source) {
                    int e = pred[u];
                    path.push_back(e);
                    u = g.other(e,u);
                }
                std::reverse(path.begin(),path.end());
                return d;
            }
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.outgoing || known[a.edge] == blocked) continue;
                int v = a.v;
                int nq = q + (known[a.edge] == unknown);
                Length nd = d + g.links[a.edge].cm;
                if (unknowns[v] == -1 || std::tie(nq,nd) < std::tie(unknowns[v],distance[v]))
                    push(v,nq,nd,a.edge);
            }
        }
        return infinity;
    }
};

class Marks {
    const Network &g;
    std::vector<unsigned char> marked;
    Index work;
    std::size_t head = 0;

    void add(int u) {
        if (!marked[u]) {
            marked[u] = 1;
            work.push_back(u);
        }
    }

public:
    explicit Marks(const Network &graph) : g(graph), marked(g.n) {}

    bool contains(int x) const { return marked[x]; }

    void reset(int s, int t) {
        for (int x : work) marked[x] = 0;
        work.clear();
        head = 0;
        add(s);
        add(t);
    }

    // Only a new verified predecessor of an already marked vertex can
    // evade the ordinary queue scan. Deal with it as soon as it appears.
    void reveal(int e, unsigned char permissions) {
        const auto &link = g.links[e];
        if ((permissions & 1) && marked[link.v]) add(link.u);
        if ((permissions & 2) && marked[link.u]) add(link.v);
    }

    void expand(const CachedIndex &parent, const Observations &known, bool new_tree) {
        // A new failure can change every immediate postdominator.
        if (new_tree) head = 0;
        while (head < work.size()) {
            int x = work[head++];
            if (parent[x] < 0) throw std::logic_error("unreachable mark");
            add(parent[x]);
            for (auto j = g.offset[x]; j < g.offset[x+1]; ++j) {
                const auto &a = g.adj[j];
                if (a.incoming && known[a.edge] == open) add(a.v);
            }
        }
    }
};

class Traveller {
    using Inspect = std::function<bool(int,bool)>;
    using Step = std::function<void(int)>;
    const Network &g;
    const bool fewer;
    const int search_limit;
    ForecastCache cache;
    Witness finder;
    Marks marks;
    Observations known;
    std::vector<unsigned char> permitted;
    Index seen, failed, path;
    bool refresh = false, marking = false;
    ForecastCache::Plan plan;

    bool learn(int e, bool remote, const Inspect &inspect) {
        if (known[e] != unknown) return known[e] == open;
        seen.push_back(e);
        if (inspect(e,remote)) {
            known[e] = open;
            if (marking) marks.reveal(e,permitted[e]);
            return true;
        }
        known[e] = blocked;
        failed.insert(std::lower_bound(failed.begin(),failed.end(),e),e);
        refresh = true;
        return false;
    }

    void observe(int u, const Inspect &inspect) {
        for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) learn(g.adj[j].edge,false,inspect);
    }

    bool check(const Inspect &inspect) {
        for (int e : path)
            if (!learn(e,true,inspect)) return false;
        return true;
    }

    int next(int x) const {
        int edge = (*plan.pred)[x];
        if (edge < 0) throw std::logic_error("missing tree successor");
        return edge;
    }

    Length initial(int x, int t) const {
        Length sum = 0;
        while (x != t) {
            int e = next(x);
            sum += g.links[e].cm;
            x = g.other(e,x);
        }
        return sum;
    }

    template<class Target>
    void segment(int x, Target stop) {
        path.clear();
        while (!stop(x)) {
            int e = next(x);
            path.push_back(e);
            x = g.other(e,x);
        }
    }

    // Return path cost includes the proposed step. Leave its remaining
    // edges in path for the handshake with the remote status callback.
    Length option(int u, int v, int e, Length budget) {
        Length w = g.links[e].cm;
        if (w >= budget) return infinity;
        if (permitted[e] == 3 && w+w <= budget) {
            path.clear();
            return w+w;
        }
        Length d = finder.find(v,known,[u](int x) { return x == u; },path,search_limit);
        return d <= budget-w ? w+d : infinity;
    }

    void move(int &u, int e, const Step &step) const {
        if (known[e] != open) throw std::logic_error("unverified step");
        step(e);
        u = g.other(e,u);
    }

public:
    explicit Traveller(const Network &graph, bool fewer_checks = false)
        : g(graph), fewer(fewer_checks), search_limit(fewer ? 65536 : 128),
          cache(g), finder(g), marks(g), known(g.links.size()),
          permitted(g.links.size()) {
        for (int x = 0; x < g.n; ++x) {
            for (auto j = g.offset[x]; j < g.offset[x+1]; ++j) {
                const auto &a = g.adj[j];
                if (a.outgoing) permitted[a.edge] |= g.links[a.edge].u == x ? 1 : 2;
            }
        }
    }

    bool run(int s, int t, int code, const Inspect &inspect, const Step &step) {
        // All follow-up rules use mode 4's marks and physical witnesses.
        const int mode = fewer ? 4 : code;
        const Pricing pricing = fewer ? static_cast<Pricing>(code)
                                      : (mode >= 5 ? Pricing::previous : Pricing::plain);
        for (int e : seen) known[e] = unknown;
        seen.clear();
        failed.clear();
        marking = mode == 4 || mode == 5;
        if (marking) marks.reset(s,t);
        refresh = true;
        bool initial_budget = mode == 2 || mode == 3;
        Length budget = 0;
        int u = s;
        while (u != t) {
            observe(u,inspect);
            bool changed = refresh;
            if (changed) {
                plan = cache.get(t,failed,known,mode,pricing);
                refresh = false;
            }
            int e = (*plan.pred)[u];
            if (e < 0) return false;
            int v = g.other(e,u);
            if (initial_budget) {
                budget = initial(u,t) / (mode == 2 ? 4 : 1);
                initial_budget = false;
            }
            if (mode == 6) {
                move(u,e,step);
            } else if (marking) {
                marks.expand(*plan.parent,known,changed);
                if (!marks.contains(v)) {
                    auto marked = [&](int x) { return marks.contains(x); };
                    if (finder.find(v,known,marked,path,search_limit) == infinity) segment(v,marked);
                    if (!check(inspect)) continue;
                }
                move(u,e,step);
            } else {
                int y = mode == 0 ? t : (*plan.parent)[u];
                if (v == y) {
                    move(u,e,step);
                    continue;
                }
                Length debit = option(u,v,e,budget);
                if (debit != infinity) {
                    if (!check(inspect)) continue;
                    budget -= debit;
                    move(u,e,step);
                    continue;
                }
                // Checking the entire prefix to unavoidable y makes its
                // length optimal to y despite discoveries while walking it.
                segment(u,[y](int x) { return x == y; });
                if (!check(inspect)) continue;
                for (int edge : path) {
                    move(u,edge,step);
                    if (u != y) observe(u,inspect);
                }
            }
        }
        return true;
    }
};

} // namespace guaranteed
