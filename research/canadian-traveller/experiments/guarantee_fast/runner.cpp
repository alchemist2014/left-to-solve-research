#include "travel.hpp"
#include "cap.hpp"

#include <boost/multiprecision/cpp_int.hpp>
#include <charconv>
#include <fstream>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>

namespace {

using directed::Index;
using directed::Network;
using Number = std::uint64_t;

class Row {
    std::string_view remaining;

    void skip() {
        auto pos = remaining.find_first_not_of(" \r\t");
        remaining.remove_prefix(pos == remaining.npos ? remaining.size() : pos);
    }

public:
    explicit Row(const std::string &s) : remaining(s) {}

    Number read(Number maximum = std::numeric_limits<Number>::max()) {
        skip();
        auto pos = remaining.find_first_of(" \r\t");
        auto word = remaining.substr(0,pos);
        const char *end = word.data()+word.size();
        Number value;
        auto parsed = std::from_chars(word.data(),end,value);
        if (parsed.ec != std::errc{} || parsed.ptr != end || value > maximum)
            throw std::invalid_argument("missing, malformed or out-of-range unsigned field");
        remaining.remove_prefix(word.size());
        return value;
    }

    void finish() {
        skip();
        if (!remaining.empty()) throw std::invalid_argument("unexpected extra field");
    }
};

Network read_graph(const char *file) {
    std::ifstream input(file);
    std::string line;
    if (!std::getline(input,line)) throw std::invalid_argument("missing graph header");
    Row header(line);
    int n = int(header.read(std::numeric_limits<int>::max()-1));
    int m = int(header.read(std::numeric_limits<int>::max()));
    header.finish();
    if (n == 0) throw std::invalid_argument("expected a positive vertex count");
    std::vector<directed::Link> links;
    std::vector<unsigned char> flags;
    for (int i = 0; i < m; ++i) {
        if (!std::getline(input,line)) throw std::invalid_argument("missing graph row");
        Row row(line);
        int u = int(row.read(n-1));
        int v = int(row.read(n-1));
        Number length = row.read();
        int forward = int(row.read(1));
        int reverse = int(row.read(1));
        row.finish();
        links.push_back({u,v,length});
        flags.push_back(static_cast<unsigned char>(forward+2*reverse));
    }
    if (std::getline(input,line) || input.bad()) throw std::invalid_argument("invalid graph tail");
    return Network(n,std::move(links),flags);
}

// Only this world knows the hidden statuses. It enforces chronology and
// direction at the callback boundary, separately from the policy.
class World {
    const Network &g;
    int pos = -1, target = -1;
    std::vector<unsigned char> closed, seen;
    Index hidden, observed, steps;
    std::vector<std::pair<std::size_t,int>> checks;
    boost::multiprecision::cpp_int cost;

public:
    explicit World(const Network &graph) : g(graph), closed(g.links.size()), seen(g.links.size()) {}

    void load(int s, int t, Row &row) {
        for (int e : hidden) closed[e] = 0;
        for (int e : observed) seen[e] = 0;
        hidden.clear();
        observed.clear();
        steps.clear();
        checks.clear();
        cost = 0;
        pos = s;
        target = t;
        int count = int(row.read(g.links.size()));
        for (int i = 0; i < count; ++i) {
            int e = int(row.read(g.links.size()-1));
            if (closed[e]) throw std::invalid_argument("duplicate failure");
            closed[e] = 1;
            hidden.push_back(e);
        }
        row.finish();
    }

    bool inspect(int e, bool remote) {
        const auto &link = g.links.at(e);
        bool incident = link.u == pos || link.v == pos;
        if (pos == target || remote == incident || seen[e])
            throw std::logic_error("invalid disclosure");
        if (remote) checks.emplace_back(steps.size(),e);
        observed.push_back(e);
        seen[e] = 1;
        return !closed[e];
    }

    void move(int e) {
        if (pos == target || closed.at(e)) throw std::logic_error("movement unavailable");
        int v = -1;
        for (auto j = g.offset[pos]; j < g.offset[pos+1]; ++j) {
            const auto &a = g.adj[j];
            if (!seen[a.edge]) throw std::logic_error("missing local observation");
            if (a.edge == e && a.outgoing) v = a.v;
        }
        if (v < 0) throw std::logic_error("direction or continuity violation");
        cost += g.links[e].cm;
        steps.push_back(e);
        pos = v;
    }

    void report(Number id, bool complete, const guaranteed::CapStats *stats) const {
        if (complete != (pos == target)) throw std::logic_error("arrival mismatch");
        std::cout << id << ' ';
        if (complete) std::cout << cost;
        else std::cout << -1;
        std::cout << ' ' << steps.size();
        for (int e : steps) std::cout << ' ' << e;
        std::cout << ' ' << checks.size();
        for (auto [when,e] : checks) std::cout << ' ' << when << ' ' << e;
        if (stats) {
            std::cout << ' ' << stats->searches << ' ' << stats->cutoffs << ' '
                      << stats->planned << ' ' << stats->plans.size();
            for (int scale : stats->plans) std::cout << ' ' << scale;
        }
        std::cout << '\n' << std::flush;
        if (!std::cout) throw std::runtime_error("output write failed");
    }
};

} // namespace

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Number count = 0;
    try {
        const bool fewer = argc == 3 && std::string_view(argv[2]) == "--fewer";
        const bool cap = argc == 3 && std::string_view(argv[2]) == "--cap";
        if (argc != 2 && !fewer && !cap)
            throw std::invalid_argument("usage: runner GRAPH_FILE [--fewer|--cap]");
        const Network g = read_graph(argv[1]);
        std::optional<guaranteed::Traveller> legacy;
        std::optional<guaranteed::CapTraveller> capped;
        if (cap) capped.emplace(g);
        else legacy.emplace(g,fewer);
        World world(g);
        std::string line;
        while (std::getline(std::cin,line)) {
            ++count;
            Row row(line);
            Number id = row.read();
            int s = int(row.read(g.n-1));
            int t = int(row.read(g.n-1));
            int code = int(row.read(cap ? 8 : 6));
            world.load(s,t,row);
            auto inspect = [&](int e, bool remote) { return world.inspect(e,remote); };
            auto step = [&](int e) { world.move(e); };
            bool success = cap ? capped->run(s,t,code,inspect,step)
                               : legacy->run(s,t,code,inspect,step);
            world.report(id,success,cap ? &capped->stats() : nullptr);
        }
        if (std::cin.bad()) throw std::runtime_error("error reading requests");
        return 0;
    } catch (const std::exception &error) {
        if (count) std::cerr << "request " << count << ": ";
        std::cerr << error.what() << '\n';
        return 1;
    }
}
