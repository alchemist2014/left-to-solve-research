// Independent index format. The Python reference supplies replacement distances.
// Raw length and permission triples determine both the arc order and reversals.
#pragma once
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace replay {
using Cm = std::int64_t;
constexpr Cm MAX_CM = 1LL << 54;
constexpr Cm NO_RETURN = -1, FULL = -2;

inline void check(bool condition, const char *reason) {
    if (!condition) throw std::runtime_error(reason);
}

inline Cm number(std::istream &in, Cm low, Cm high, const char *reason) {
    Cm x = 0;
    check(bool(in >> x), "truncated or non-integer input");
    check(low <= x && x <= high, reason);
    return x;
}

inline int integer(std::istream &in, int lo, int hi, const char *reason) {
    return int(number(in, lo, hi, reason));
}

struct Segment { int id; Cm length; int permission; };
struct Chain {
    int u, v;
    Cm length = 0;
    std::vector<Segment> positions;
    int forward = -1, reverse = -1;
};

struct Arc {
    int tail, head, road;
    std::vector<Cm> backtrack; // one entry per position in travel order
};

struct Target {
    std::vector<Cm> clear, extra;
    std::vector<int> first;
    std::vector<std::vector<std::pair<int, Cm>>> changes;
};

struct Index {
    int n, m, sites, physical;
    std::map<int, int> lookup;
    std::vector<int> keys, vertex;
    std::vector<Chain> chains;
    std::vector<Arc> arcs;
    std::vector<std::vector<int>> incoming;
    std::vector<std::vector<Cm>> source;
    std::vector<Target> target;

    int site(std::istream &in) const {
        int key = integer(in, 0, std::numeric_limits<int>::max(), "bad site");
        auto it = lookup.find(key);
        check(it != lookup.end(), "unknown site");
        return it->second;
    }

    explicit Index(std::istream &in) {
        n = integer(in, 2, 100000, "vertex count");
        m = integer(in, 1, 200000, "chain count");
        sites = integer(in, 2, std::min(n, 61), "site count");
        physical = integer(in, m, 2000000, "physical count");
        incoming.resize(n);
        std::vector<bool> occupied(n), used(physical);
        for (int i = 0; i < sites; ++i) {
            int key = integer(in, 0, std::numeric_limits<int>::max(), "bad site key");
            int x = integer(in, 0, n-1, "bad site vertex");
            check((i == 0 || keys.back() < key) && !occupied[x], "site order");
            occupied[x] = true;
            lookup.emplace(key, i);
            keys.push_back(key);
            vertex.push_back(x);
        }
        Cm total = 0;
        for (int e = 0; e < m; ++e) read_chain(in, used, total);
        source.assign(sites, std::vector<Cm>(n));
        for (int i = 0; i < sites; ++i) {
            check(site(in) == i, "source order");
            for (Cm &d : source[i]) d = number(in, -1, total, "bad source distance");
            check(source[i][vertex[i]] == 0, "bad source root");
        }
        target.resize(sites);
        for (int j = 0; j < sites; ++j) read_target(in, j, total);
        std::string rest;
        check(!(in >> rest) && in.eof(), "extra index input");
    }

private:
    int add_arc(int edge, const Chain &chain, bool reverse) {
        Arc arc{reverse ? chain.v : chain.u, reverse ? chain.u : chain.v, edge, {}};
        Cm distance = 0;
        for (size_t i = 0; i < chain.positions.size(); ++i) {
            size_t j = reverse ? chain.positions.size()-1-i : i;
            const auto &step = chain.positions[j];
            if (!(step.permission & (reverse ? 2 : 1))) return -1;
            arc.backtrack.push_back(distance);
            if (distance >= 0 && step.permission == 3) distance += step.length;
            else distance = NO_RETURN;
        }
        int id = int(arcs.size());
        incoming[arc.head].push_back(id);
        arcs.push_back(std::move(arc));
        return id;
    }

    void read_chain(std::istream &in, std::vector<bool> &used, Cm &total) {
        int u = integer(in, 0, n-1, "bad endpoint");
        int v = integer(in, u+1, n-1, "bad endpoint order");
        int width = integer(in, 1, physical, "bad chain width");
        Chain road{u, v, 0, {}};
        for (int i = 0; i < width; ++i) {
            int id = integer(in, 0, physical-1, "bad segment ID");
            check(!used[id], "duplicate physical ID");
            used[id] = true;
            Cm length = number(in, 1, MAX_CM-total, "bad length");
            int permissions = integer(in, 0, 3, "bad permission");
            road.positions.push_back({id, length, permissions});
            road.length += length;
            total += length;
        }
        road.forward = add_arc(int(chains.size()), road, false);
        road.reverse = add_arc(int(chains.size()), road, true);
        chains.push_back(std::move(road));
    }

    void read_target(std::istream &in, int j, Cm total) {
        check(site(in) == j, "target order");
        Target &out = target[j];
        out.changes.resize(sites);
        for (int i = 0; i < n; ++i) {
            out.clear.push_back(number(in, -1, total, "bad clear distance"));
            out.first.push_back(integer(in, -1, m-1, "bad first edge"));
            out.extra.push_back(number(in, -1, total, "bad local gap"));
        }
        check(out.clear[vertex[j]] == 0, "bad target root");
        std::vector<int> touched(m, -1);
        for (int i = 0; i < sites; ++i) {
            if (i == j) continue;
            check(site(in) == i, "demand order");
            Cm direct = source[i][vertex[j]];
            check(direct > 0 && direct == out.clear[vertex[i]], "inconsistent pair");
            int count = integer(in, 0, n-1, "change count");
            for (int k = 0; k < count; ++k) {
                int e = integer(in, 0, m-1, "changed edge");
                Cm gap = number(in, -1, total, "bad source gap");
                check(gap != 0 && touched[e] != i, "duplicate or zero correction");
                touched[e] = i;
                out.changes[i].emplace_back(e, gap);
            }
        }
    }
};
} // namespace replay
