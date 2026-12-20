// Two common purchases. Output all positive singles, positive same-chain
// pairs, and joint gains strictly exceeding either single on distinct chains.
// Include the project root and compile as C++17. The input index must have
// independently checked deletion distances, as in the shared-report audit.
#include "experiments/shared_audit/index.hpp"
#include <array>
#include <functional>
#include <iostream>
#include <set>

namespace {
using namespace replay;
using Report = std::array<int, 3>; // chain, first, count in stored orientation
using Savings = std::map<Report, Cm>;
using Pair = std::array<Report, 2>;
using Effects = std::map<Pair, Cm>;
Pair ordered(Report a, Report b) {
    return a < b ? Pair{a,b} : Pair{b,a};
}
Cm single(const Savings& s, Report a) {
    auto it = s.find(a);
    return it == s.end() ? 0 : it->second;
}
constexpr Cm INF = 8 * MAX_CM;

struct Road {
    int id, head;
    Cm length;
    std::vector<Cm> penalty; // round trip to each unpaid position, in travel order
    Report offer{};
    size_t reaches = 0, twice = 0;
    Report next{};
    std::vector<int> index{};
    std::vector<std::pair<Pair,size_t>> same{};

    // Independently locate the first failed recovery test among all unpaid
    // positions. Any later unpaid failure requires coverage as well.
    size_t needed(const Target& t, int u, Cm elapsed, Cm direct, Cm change) const {
        if (change < 0 || penalty.empty()) return 0;
        Cm gap = t.first[u] == id ? t.extra[u] : 0;
        if (gap < 0) return penalty.size();
        Cm room = 2 * (direct + change) - (elapsed + t.clear[u] + gap);
        auto first = std::upper_bound(penalty.begin(), penalty.end(), room);
        return size_t(penalty.end() - first);
    }
};

// Searches for separate reports need not share a heap. Reuse the same
// scratch space after each one, retaining the ordinary labels for dominance.
struct Search {
    using Item = std::pair<Cm, int>;
    std::vector<Cm> at;
    std::vector<int> seen;
    std::vector<Item> queue;

    explicit Search(int size) : at(size, INF) {}
    void reset() {
        for (int v : seen) at[v] = INF;
        seen.clear();
        queue.clear();
    }
    void push(int v, Cm arrival, Cm estimate) {
        if (at[v] == INF) seen.push_back(v);
        at[v] = arrival;
        queue.emplace_back(estimate, v);
        std::push_heap(queue.begin(), queue.end(), std::greater<Item>{});
    }
    Item pop() {
        std::pop_heap(queue.begin(), queue.end(), std::greater<Item>{});
        Item item = queue.back();
        queue.pop_back();
        return item;
    }
};

struct Start { const Road* arc; Cm elapsed; size_t need; };

class Two {
    const Index& graph;
    bool single_only;
    Cm span;
    std::vector<char> paid;
    std::vector<std::vector<Road>> out;
    std::vector<Cm> changes;
    Search fixed, middle, after;
    std::vector<Start> first, second;

    void cover(Report r) {
        auto [e, i, n] = r;
        const auto& path = graph.chains.at(e).positions;
        check(i >= 0 && n > 0 && n <= int(path.size()) - i, "bad report extent");
        Cm length = 0;
        for (int k = i; k < i+n; ++k) {
            length += path[k].length;
            paid[path[k].id] = true;
        }
        check(n == 1 || length <= span, "report too long");
    }

    // Reconstruct orientation and reversibility from raw permissions. The
    // interval width uses physical boundaries, including any paid gaps.
    Road* add(int e, bool backwards) {
        const auto& c = graph.chains[e];
        int u = backwards ? c.v : c.u, v = backwards ? c.u : c.v;
        Road arc{e, v, c.length, {}};
        struct Hole { int index; Cm start, end; };
        std::vector<Hole> holes;
        Cm offset = 0;
        bool reversible = true;
        int n = int(c.positions.size());
        for (int k = 0; k < n; ++k) {
            int i = backwards ? n-1-k : k;
            const auto& p = c.positions[i];
            if (!(p.permission & (backwards ? 2 : 1))) return nullptr;
            if (!paid[p.id]) {
                holes.push_back({i, offset, offset + p.length});
                arc.index.push_back(i);
                arc.penalty.push_back(reversible ? 2 * offset : INF);
            }
            offset += p.length;
            reversible &= p.permission == 3;
        }
        auto take = [&](size_t& stop) {
            size_t j = stop-1;
            size_t i = j;
            while (i > 0 && holes[j].end - holes[i-1].start <= span) --i;
            int lo = std::min(holes[i].index, holes[j].index);
            int hi = std::max(holes[i].index, holes[j].index);
            stop = i;
            return Report{e, lo, hi-lo+1};
        };
        size_t stop = holes.size();
        if (stop) {
            arc.offer = take(stop);
            arc.reaches = holes.size()-stop;
            if (stop) arc.next = take(stop);
            arc.twice = holes.size()-stop;
        }
        out[u].push_back(std::move(arc));
        return &out[u].back();
    }

    // Two reports on one chain either extend one end twice, or start
    // at the two opposite ends. Test all resulting unions in both directions.
    void catalogue(int e) {
        Road* forward = add(e, false);
        Road* reverse = add(e, true);
        if (single_only) return;
        std::set<Pair> pairs;
        for (const auto* arc : {forward, reverse})
            if (arc && arc->next[2]) pairs.insert(ordered(arc->offer, arc->next));
        if (forward && reverse && forward->offer != reverse->offer)
            pairs.insert(ordered(forward->offer, reverse->offer));
        for (auto* arc : {forward, reverse}) {
            if (!arc) continue;
            for (auto p : pairs) {
                size_t count = 0;
                for (auto it = arc->index.rbegin(); it != arc->index.rend(); ++it) {
                    auto contains = [&](Report r) { return r[1] <= *it && *it < r[1]+r[2]; };
                    if (!contains(p[0]) && !contains(p[1])) break;
                    ++count;
                }
                check(count <= arc->twice, "bad two-interval bound");
                if (count) arc->same.emplace_back(p, count);
            }
        }
    }

    // Each pass traverses fixed-feasible roads, recording a next unsupported
    // road while an extra report remains. Separate searches retain the labels
    // of the two earlier layers for dominance, without sharing a priority queue.
    template<int layer>
    Cm run(const Target& t, int dest, Cm direct, int origin, Cm time, Cm cutoff, int skip = -1) {
        Search& work = layer == 0 ? fixed : layer == 1 ? middle : after;
        work.reset();
        work.push(origin, time, time + t.clear[origin]);
        while (!work.queue.empty()) {
            auto [score, u] = work.pop();
            Cm elapsed = work.at[u];
            if (score != elapsed + t.clear[u]) continue;
            if (u == dest) {
                return elapsed;
            }
            for (const auto& arc : out[u]) {
                int v = arc.head;
                Cm next = elapsed + arc.length;
                if (next >= work.at[v] || t.clear[v] < 0) continue;
                if (layer && next >= fixed.at[v]) continue;
                if (layer == 2 && next >= middle.at[v]) continue;
                Cm estimate = next + t.clear[v];
                if (estimate >= cutoff) continue;
                size_t need = arc.needed(t, u, elapsed, direct, changes[arc.id]);
                if (need == 0) work.push(v, next, estimate);
                else if (layer == 0 && need <= (single_only ? arc.reaches : arc.twice))
                    first.push_back({&arc, next, need});
                else if (layer == 1 && skip >= 0 && arc.id != skip && need <= arc.reaches)
                    second.push_back({&arc, next, need});
            }
        }
        return INF;
    }

    void trip(int i, int j) {
        int s = graph.vertex[i], dest = graph.vertex[j];
        const auto& t = graph.target[j];
        Cm direct = t.clear[s];
        for (auto [e, d] : t.changes[i]) changes[e] = d;
        first.clear();
        Cm base = run<0>(t, dest, direct, s, 0, 2*direct + 1);
        check(base != INF, "fixed plan fails to serve demand");
        Savings gains;
        std::map<Report, std::pair<int,int>> spans;
        Effects joint;
        for (auto [a, time, n] : first) {
            int v = a->head;
            if (time >= fixed.at[v] || time + t.clear[v] >= base) continue;
            bool one = n <= a->reaches;
            second.clear();
            Cm price = run<1>(t, dest, direct, v, time, base, one && !single_only ? a->id : -1);
            if (price < base) {
                check(direct <= price, "invalid gain");
                if (one) {
                    // The improving traversal starts at earliest fixed arrival.
                    // A replacement report needs precisely this unpaid range.
                    int lo = a->index[a->index.size()-n], hi = a->index.back();
                    if (hi < lo) std::swap(lo,hi);
                    check(gains.emplace(a->offer,base-price).second, "repeated single gain");
                    spans.emplace(a->offer,std::make_pair(lo,hi));
                }
                for (const auto& [p, depth] : a->same)
                    if (n <= depth) joint[p] = std::max(joint[p], base-price);
            }
            for (auto [b, when, count] : second) {
                int u = b->head;
                Cm cutoff = std::min(price, base-single(gains,b->offer));
                if (when >= middle.at[u] || when + t.clear[u] >= cutoff) continue;
                auto pair = ordered(a->offer, b->offer);
                auto it = joint.find(pair);
                if (it != joint.end()) cutoff = std::min(cutoff, base-it->second);
                if (when + t.clear[u] >= cutoff) continue;
                Cm cost = run<2>(t, dest, direct, u, when, cutoff);
                if (cost < cutoff) {
                    check(cost >= direct, "impossible joint gain");
                    joint[pair] = base-cost;
                }
            }
        }
        for (auto [e, d] : t.changes[i]) changes[e] = 0;
        std::cout << '[' << graph.keys[i] << ',' << graph.keys[j] << ',' << base << ",[";
        bool comma = false;
        for (const auto& [r, gain] : gains) {
            if (comma) std::cout << ',';
            comma = true;
            std::cout << '[' << r[0] << ',' << r[1] << ',' << r[2] << ',' << gain
                      << ',' << spans.at(r).first << ',' << spans.at(r).second << ']';
        }
        std::cout << "],[";
        comma = false;
        for (const auto& [pair, gain] : joint) {
            const auto& a = pair[0];
            const auto& b = pair[1];
            if (a[0] != b[0] && gain <= std::max(single(gains,a),single(gains,b))) continue;
            if (comma) std::cout << ',';
            comma = true;
            std::cout << '[' << a[0] << ',' << a[1] << ',' << a[2] << ','
                      << b[0] << ',' << b[1] << ',' << b[2] << ',' << gain << ']';
        }
        std::cout << "]]\n";
    }

public:
    Two(const Index& index, std::istream& in, bool singles)
      : graph(index), single_only(singles), span(number(in, -1, MAX_CM, "bad span")),
        paid(index.physical), out(index.n), changes(index.m), fixed(index.n), middle(index.n), after(index.n) {
        if (span < 0) span = MAX_CM;
        int n = integer(in, 0, std::numeric_limits<int>::max(), "bad report count");
        std::set<Report> unique;
        for (int k = 0; k < n; ++k) {
            Report r{integer(in, 0, graph.m-1, "bad chain"),
                     integer(in, 0, graph.physical-1, "bad start"),
                     integer(in, 1, graph.physical, "bad width")};
            check(unique.insert(r).second, "duplicate report");
            cover(r);
        }
    }

    void analyze(const std::vector<std::pair<int,int>>& requests) {
        for (int e = 0; e < graph.m; ++e) catalogue(e);
        for (auto [i,j] : requests) trip(i,j);
    }
};
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    check(argc == 2 || (argc == 3 && std::string(argv[2]) == "single"), "usage: upgrades index [single]");
    std::ifstream file(argv[1]);
    Index graph(file);
    Two audit(graph, std::cin, argc == 3);
    std::vector<std::pair<int,int>> trips;
    std::pair<int,int> previous{-1, -1};
    while (std::cin >> std::ws && !std::cin.eof()) {
        int i = graph.site(std::cin), j = graph.site(std::cin);
        std::pair<int,int> order{j, i};
        check(i != j && previous < order, "invalid trip or order");
        previous = order;
        trips.emplace_back(i, j);
    }
    check(std::cin.eof() && !std::cin.bad() && !trips.empty(), "invalid trip list");
    audit.analyze(trips);
    check(bool(std::cout.flush()), "write failed");
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
