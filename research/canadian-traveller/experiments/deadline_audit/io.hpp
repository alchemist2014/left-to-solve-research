#pragma once
#include "audit.hpp"
#include <openssl/sha.h>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>

namespace audit {

inline std::string digest(const std::vector<int>& checks) {
    std::string bytes;
    for (int id : checks) {
        if (!bytes.empty()) bytes.push_back(' ');
        bytes += std::to_string(id);
    }
    unsigned char hash[SHA256_DIGEST_LENGTH];
    require(SHA256(reinterpret_cast<const unsigned char*>(bytes.data()), bytes.size(), hash),
            "SHA-256 unavailable");
    std::string result;
    for (unsigned char c : hash) {
        result.push_back("0123456789abcdef"[c >> 4]);
        result.push_back("0123456789abcdef"[c & 15]);
    }
    return result;
}

template<typename T>
inline std::vector<T> read_list(std::istream& input, int count) {
    std::vector<T> result(count);
    for (T& x : result) require(bool(input >> x), "truncated list");
    return result;
}

inline void end_of_input(std::istream& input) {
    std::string extra;
    require(!(input >> extra) && input.eof(), "extra or invalid input");
}

struct Dataset {
    Graph graph{0};
    std::map<int, int> site, original;
    std::vector<int> terminals;
    int raw_n, raw_m;

    explicit Dataset(const std::string& file) {
        std::ifstream input(file);
        int n, m, count;
        require(bool(input >> n >> m >> count >> raw_n >> raw_m) &&
                count == 61 && n >= count && n <= 100000 && raw_n >= n && raw_n <= 2000000 &&
                m > 0 && m <= 200000 && raw_m >= m && raw_m <= 2000000, "bad road header");
        graph = Graph(n);
        graph.arcs.reserve(2 * m);
        graph.edges.reserve(m);
        for (int i = 0; i < count; ++i) {
            int key, u, v;
            require(bool(input >> key >> u >> v) && site.emplace(key, u).second &&
                    original.emplace(key, v).second && u >= 0 && u < n && v >= 0 && v < raw_n,
                    "bad site");
            terminals.push_back(u);
        }
        std::vector<bool> active(raw_m);
        for (int e = 0; e < m; ++e) {
            int u, v, k, f, b;
            Dist w;
            require(bool(input >> u >> v >> w >> k >> f >> b) && k > 0 && k <= raw_m &&
                    f >= 0 && f <= k && b >= 0 && b <= k, "bad road row");
            auto ids = read_list<int>(input, k);
            auto go = read_list<Dist>(input, f);
            auto back = read_list<Dist>(input, b);
            for (int id : ids) {
                require(id >= 0 && id < raw_m && !active[id], "bad or repeated raw ID");
                active[id] = true;
            }
            graph.add(u, v, w, ids, go, back);
        }
        end_of_input(input);
    }
};

struct Witness {
    int checks;
    Dist length;
    std::string sha;
    std::vector<int> path;

    void verify(const Evaluation& evaluation) const {
        require(length == evaluation.length, "wrong clear length");
        require(checks == int(evaluation.queries.size()), "wrong query count");
        require(sha == digest(evaluation.queries), "wrong ordered query IDs");
    }
};

struct Row {
    int s, t, mandatory;
    Dist opt;
    std::array<Witness, 8> base, best;

    explicit Row(std::istream& input, const Dataset& data) {
        require(bool(input >> s >> t >> opt >> mandatory) && s != t &&
                data.site.count(s) && data.site.count(t), "bad trip");
        for (auto* group : {&base, &best}) {
            int previous = INT_MAX;
            for (Witness& w : *group) {
                int k;
                require(bool(input >> w.checks >> w.length >> w.sha >> k) &&
                        w.checks >= 0 && w.checks <= previous && k > 0 && k < data.graph.n,
                        "bad witness header or nonmonotone price");
                w.path = read_list<int>(input, k);
                previous = w.checks;
            }
        }
    }
};

}  // namespace audit
