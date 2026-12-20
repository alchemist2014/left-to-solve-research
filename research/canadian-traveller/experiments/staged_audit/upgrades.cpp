// Independent check of the sparse two-purchase ledger. Fixed-only prefixes,
// then reverse suffixes carrying at most one newly purchased report.
#include "experiments/shared_audit/index.hpp"
#include <array>
#include <functional>
#include <iostream>
#include <queue>
#include <set>
#include <tuple>
#include <unordered_map>

namespace {
using namespace replay;
using R = std::array<int,3>;
using Duo = std::pair<R,R>;
constexpr R NONE{-1,0,0};
constexpr Cm FAR = MAX_CM * 8;

struct Gate {
    R item = NONE;
    Cm fixed = FULL, grant = FULL;
    std::vector<std::pair<Duo,Cm>> paired;
};

bool covers(R r, int position) {
    return r[1] <= position && position < r[1] + r[2];
}

Duo sorted(R x, R y) { return x < y ? Duo{x,y} : Duo{y,x}; }

struct Catalog {
    const Index& g;
    bool single_only;
    Cm range;
    std::vector<char> paid;
    std::vector<Gate> gate;
    std::vector<std::vector<int>> out;

    // Among all legal intervals covering the unpaid position nearest the
    // exit, maximize newly paid positions, then minimize the number of steps.
    R choose(int a, R prior = NONE) const {
        if (a < 0) return NONE;
        const auto& d = g.arcs[a];
        const auto& c = g.chains[d.road];
        int n = int(c.positions.size());
        const auto unpaid = [&](int k) {
            return !paid[c.positions[k].id] && !covers(prior,k);
        };
        int anchor = -1;
        for (int i = 0; i < n; ++i) {
            if (unpaid(i)) anchor = i;
            if (anchor >= 0 && d.head == c.u) break;
        }
        if (anchor < 0) return NONE;
        int best = 0;
        R selected = NONE;
        for (int lo = 0; lo <= anchor; ++lo) {
            Cm width = 0;
            int newly = 0;
            for (int j = lo; j < n; ++j) {
                width += c.positions[j].length;
                if (width > range && j > lo) break;
                newly += unpaid(j);
                if (j < anchor) continue;
                int size = j - lo + 1;
                if (newly > best || (newly == best && size < selected[2])) {
                    best = newly;
                    selected = {d.road, lo, size};
                }
            }
        }
        check(best > 0, "no interval at exit");
        return selected;
    }

    Cm offset(int a, Duo plus) const {
        const auto& arc = g.arcs[a];
        const auto& c = g.chains[arc.road];
        int n = int(c.positions.size());
        for (int k = n-1; k >= 0; --k) {
            int i = arc.tail == c.u ? k : n-1-k;
            if (paid[c.positions[i].id] || covers(plus.first,i) || covers(plus.second,i))
                continue;
            return arc.backtrack[k];
        }
        return FULL;
    }

    explicit Catalog(const Index& index, std::istream& in, bool singles)
        : g(index), single_only(singles), range(number(in,-1,MAX_CM,"bad span")), paid(g.physical),
          gate(g.arcs.size()), out(g.n) {
        if (range < 0) range = MAX_CM;
        int count = integer(in,0,std::numeric_limits<int>::max(),"bad report count");
        std::set<R> seen;
        for (int q = 0; q < count; ++q) {
            int e = integer(in,0,g.m-1,"bad road");
            const auto& c = g.chains[e];
            int first = integer(in,0,int(c.positions.size())-1,"bad first");
            int size = integer(in,1,int(c.positions.size())-first,"bad width");
            check(seen.insert({e,first,size}).second,"duplicate report");
            Cm length = 0;
            for (int k = first; k < first+size; ++k) {
                length += c.positions[k].length;
                paid[c.positions[k].id] = true;
            }
            check(size == 1 || length <= range,"report too wide");
        }
        for (const auto& c : g.chains) {
            std::set<Duo> unions;
            R left = choose(c.reverse), right = choose(c.forward);
            if (!single_only && left != NONE && right != NONE && left != right)
                unions.insert(sorted(left,right));
            for (int a : {c.forward,c.reverse}) {
                if (a < 0) continue;
                out[g.arcs[a].tail].push_back(a);
                auto& b = gate[a];
                b.item = a == c.forward ? right : left;
                b.fixed = offset(a,{NONE,NONE});
                b.grant = offset(a,{b.item,NONE});
                R next = single_only ? NONE : choose(a,b.item);
                if (next != NONE) unions.insert(sorted(b.item,next));
            }
            for (int a : {c.forward,c.reverse}) {
                if (a < 0) continue;
                for (auto duo : unions) gate[a].paired.emplace_back(duo,offset(a,duo));
            }
        }
    }
};

struct Ledger {
    std::map<R,Cm> single;
    std::map<Duo,Cm> both;
    Cm alone(R q) const {
        auto it = single.find(q);
        return it == single.end() ? 0 : it->second;
    }
    static void write(R q) {
        std::cout << q[0] << ',' << q[1] << ',' << q[2] << ',';
    }
    void print(int s, int t, Cm d) const {
        std::cout << '[' << s << ',' << t << ',' << d << ",[";
        bool comma = false;
        for (const auto& [q,gain] : single) {
            if (comma) std::cout << ',';
            comma = true;
            std::cout << '[';
            write(q);
            std::cout << gain << ']';
        }
        std::cout << "],[";
        comma = false;
        for (const auto& [p,gain] : both) {
            auto [x,y] = p;
            if (x[0] != y[0] && gain <= std::max(alone(x),alone(y))) continue;
            if (comma) std::cout << ',';
            comma = true;
            std::cout << '[';
            write(x);
            write(y);
            std::cout << gain << ']';
        }
        std::cout << "]]\n";
    }
};

struct Audit {
    const Catalog& c;
    const Index& g;
    const Target* target = nullptr;
    Cm direct = 0;
    std::vector<Cm> penalty, earliest, latest;
    std::unordered_map<std::uint64_t,Cm> charged;

    explicit Audit(const Catalog& catalogue)
        : c(catalogue), g(c.g), penalty(g.m), earliest(g.n), latest(g.n) {}

    Cm expiry(int a, Cm offset) const {
        const auto& arc = g.arcs[a];
        int u = arc.tail;
        Cm extra = penalty[arc.road];
        if (extra < 0 || offset == FULL) return FAR;
        Cm local = target->first[u] == arc.road ? target->extra[u] : 0;
        if (offset == NO_RETURN || local < 0 || target->clear[u] < 0) return -1;
        return 2 * (direct + extra) - 2 * offset - target->clear[u] - local;
    }

    Cm baseline(int s, int t) {
        const auto& h = target->clear;
        std::fill(earliest.begin(),earliest.end(),FAR);
        using State = std::pair<Cm,int>;
        std::priority_queue<State,std::vector<State>,std::greater<State>> heap;
        earliest[s] = 0;
        heap.emplace(h[s],s);
        while (!heap.empty()) {
            auto [key,u] = heap.top();
            heap.pop();
            if (earliest[u]+h[u] != key) continue;
            if (u == t) return earliest[t];
            for (int a : c.out[u]) {
                const auto& arc = g.arcs[a];
                int v = arc.head;
                Cm arrival = earliest[u]+g.chains[arc.road].length;
                if (h[v] < 0 || arrival >= earliest[v] || arrival + h[v] > 2*direct) continue;
                if (earliest[u] > expiry(a,c.gate[a].fixed)) continue;
                earliest[v] = arrival;
                heap.emplace(arrival+h[v],v);
            }
        }
        throw std::runtime_error("unserved trip");
    }

    // A suffix is either ordinary or carries one report identified by the
    // orientation that needed it. An ordinary suffix can dominate any tag.
    Ledger reverse(int i, int t, Cm limit) {
        Ledger result;
        if (limit == direct) return result;
        const auto& h = g.source[i];
        std::fill(latest.begin(),latest.end(),-1);
        charged.clear();
        using State = std::tuple<Cm,Cm,int,int>;
        std::priority_queue<State,std::vector<State>,std::greater<State>> heap;
        heap.emplace(h[t],1-limit,-1,t);
        while (!heap.empty()) {
            auto [score,inverse,tag,v] = heap.top();
            heap.pop();
            Cm last = -inverse;
            if (last <= latest[v]) continue;
            if (tag < 0) {
                latest[v] = last;
            } else {
                auto key = std::uint64_t(tag)*std::uint64_t(g.n)+std::uint64_t(v);
                auto& seen = charged.try_emplace(key,-1).first->second;
                if (seen >= last) continue;
                seen = last;
            }
            Cm suffix = score-h[v];
            for (int a : g.incoming[v]) {
                const auto& arc = g.arcs[a];
                if (tag >= 0 && g.arcs[tag].road == arc.road) continue;
                int u = arc.tail;
                if (h[u] < 0) continue;
                Cm w = g.chains[arc.road].length;
                Cm when = last-w;
                if (when < h[u] || when <= latest[u]) continue;
                const auto& b = c.gate[a];
                Cm ordinary_limit = std::min(when,expiry(a,b.fixed));
                auto push = [&](int q,Cm r) {
                    if (r >= h[u] && r > latest[u])
                        heap.emplace(h[u]+w+suffix,-r,q,u);
                };
                push(tag,ordinary_limit);
                if (ordinary_limit == when) continue;
                Cm extra_limit = std::min(when,expiry(a,b.grant));
                if (!c.single_only && tag < 0 && extra_limit > ordinary_limit) push(a,extra_limit);
                Cm arrival = earliest[u];
                if (arrival > when || arrival <= ordinary_limit) continue;
                Cm saved = limit - arrival - w - suffix;
                check(saved > 0 && saved <= limit-direct,"bad reverse cost");
                if (tag < 0) {
                    if (arrival <= extra_limit)
                        result.single[b.item] = std::max(result.single[b.item],saved);
                    for (const auto& [duo,z] : b.paired)
                        if (arrival <= expiry(a,z))
                            result.both[duo] = std::max(result.both[duo],saved);
                } else if (arrival <= extra_limit) {
                    Duo p = sorted(b.item,c.gate[tag].item);
                    result.both[p] = std::max(result.both[p],saved);
                }
            }
        }
        return result;
    }

    void solve(int i, int j) {
        target = &g.target[j];
        int s = g.vertex[i], t = g.vertex[j];
        direct = g.source[i][t];
        for (auto [e,d] : target->changes[i]) penalty[e] = d;
        Cm limit = baseline(s,t);
        reverse(i,t,limit).print(g.keys[i],g.keys[j],limit);
        for (auto [e,d] : target->changes[i]) penalty[e] = 0;
    }
};
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    check(argc == 2 || (argc == 3 && std::string(argv[2]) == "single"), "usage: upgrades index [single]");
    std::ifstream file(argv[1]);
    Index graph(file);
    Catalog plans(graph,std::cin,argc == 3);
    Audit verify(plans);
    int last = -1;
    while (std::cin >> std::ws && !std::cin.eof()) {
        int i = graph.site(std::cin), j = graph.site(std::cin);
        int key = j*graph.sites+i;
        check(i != j && key > last,"invalid trip order");
        last = key;
        verify.solve(i,j);
    }
    check(std::cin.eof() && !std::cin.bad() && last >= 0,"bad requests");
    check(bool(std::cout.flush()),"write failed");
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
