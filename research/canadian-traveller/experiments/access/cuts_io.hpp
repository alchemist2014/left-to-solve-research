// Text transport shared by the two cut programs. No graph algorithms here.
#pragma once

#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace access_study {
using Pair = std::pair<int, int>;
using List = std::vector<int>;

inline void require(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}

inline int number() {
    int n;
    require(bool(std::cin >> n), "missing or malformed integer");
    return n;
}

struct Link {
    int u, v, mask;
};

struct Result {
    List singles;
    std::vector<Pair> doubles;
};

struct Input {
    int n;
    std::map<int, int> sites;
    std::vector<Link> links;
    std::map<Pair, List> hints;

    Input() {
        n = number();
        const int m = number();
        const int r = number();
        // Implementation limits for this study. The cross-checker uses
        // one 64-bit mask for all destinations, including the current site.
        require(2 <= r && r <= 64 && r <= n && n <= 10000000, "invalid panel");
        require(0 < m && m <= 10000000, "invalid chain count");
        std::set<int> seen;
        for (int i = 0; i < r; ++i) {
            int key = number(), v = number();
            require(key >= 0 && 0 <= v && v < n && seen.insert(v).second
                    && sites.emplace(key, v).second, "invalid site");
        }
        for (int i = 0; i < m; ++i) {
            int u = number(), v = number(), mask = number();
            require(0 <= u && u < n && 0 <= v && v < n && u != v
                    && 0 <= mask && mask <= 3, "invalid chain");
            links.push_back({u, v, mask});
        }
        for (int i = 0; i < r * (r - 1); ++i) {
            int s = number(), t = number(), count = number();
            require(sites.count(s) && sites.count(t) && s != t
                    && count >= 0 && count <= m, "invalid pair");
            List ordered;
            for (int j = 0; j < count; ++j) {
                int e = number();
                require(0 <= e && e < m, "invalid single cut");
                ordered.push_back(e);
            }
            std::sort(ordered.begin(), ordered.end());
            require(std::adjacent_find(ordered.begin(), ordered.end()) == ordered.end()
                    && hints.emplace(Pair{s, t}, std::move(ordered)).second,
                    "duplicate pair or single cut");
        }
        std::cin >> std::ws;
        require(std::cin.eof(), "trailing input");
    }
};

inline void write(const Pair &trip, const Result &data) {
    std::cout << trip.first << ' ' << trip.second << ' ' << data.singles.size()
              << ' ' << data.doubles.size();
    for (int e : data.singles) std::cout << ' ' << e;
    for (auto [e, f] : data.doubles) std::cout << ' ' << e << ' ' << f;
    std::cout << '\n';
    require(bool(std::cout), "output error");
}
}  // namespace access_study
