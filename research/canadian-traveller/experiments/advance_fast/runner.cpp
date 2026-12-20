#include "travel.hpp"

#include <boost/multiprecision/cpp_int.hpp>
#include <charconv>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {

using directed::Index;
using directed::Network;
using Number = std::uint64_t;

Number number(std::istream &input, Number maximum = std::numeric_limits<Number>::max()) {
    std::string word;
    if (!(input >> word)) throw std::invalid_argument("missing field");
    Number n;
    const char *end = word.data() + word.size();
    auto result = std::from_chars(word.data(), end, n);
    if (result.ec != std::errc{} || result.ptr != end || n > maximum)
        throw std::invalid_argument("invalid unsigned integer or value out of range");
    return n;
}

void end_record(std::istream &input) {
    std::string extra;
    if (input >> extra) throw std::invalid_argument("unexpected extra field");
    if (input.bad()) throw std::runtime_error("error reading input");
}

Network read_graph(const char *file) {
    std::ifstream input(file);
    std::string line;
    if (!std::getline(input, line)) throw std::invalid_argument("missing graph header");
    std::istringstream header(line);
    int n = int(number(header, std::numeric_limits<int>::max()-1));
    int m = int(number(header, std::numeric_limits<int>::max()));
    if (n == 0) throw std::invalid_argument("expected positive vertex count");
    end_record(header);
    std::vector<directed::Link> links;
    std::vector<unsigned char> flags;
    for (int i = 0; i < m; ++i) {
        int u = int(number(input, n-1));
        int v = int(number(input, n-1));
        auto length = number(input);
        int forward = int(number(input, 1));
        int reverse = int(number(input, 1));
        links.push_back({u, v, length});
        flags.push_back(static_cast<unsigned char>(forward + 2*reverse));
    }
    end_record(input);
    return Network(n, std::move(links), flags);
}

int objective(std::istream &row) {
    std::string mode;
    row >> mode;
    if (mode == "-1") return directed::fewest;
    if (mode == "-2") return directed::quarter;
    if (mode == "-3") return directed::unit;
    if (mode == "-4") return directed::fourfold;
    if (mode == "0") return directed::shortest;
    if (mode == "100000") return directed::penalty;
    throw std::invalid_argument("expected mode -4, -3, -2, -1, 0, or 100000");
}

class World {
    const Network &g;
    int pos = -1, target = -1;
    std::vector<unsigned char> closed;
    Index hidden, steps;
    std::vector<std::pair<int, int>> checks;
    boost::multiprecision::cpp_int cost;

public:
    explicit World(const Network &graph) : g(graph), closed(g.links.size()) {}

    void load(int s, int t, Number k, std::istream &input) {
        for (int e : hidden) closed[e] = 0;
        hidden.clear();
        steps.clear();
        checks.clear();
        cost = 0;
        pos = s;
        target = t;
        int count = int(number(input, std::min<Number>(k, g.links.size())));
        for (int i = 0; i < count; ++i) {
            int e = int(number(input, g.links.size()-1));
            if (closed[e]) throw std::invalid_argument("duplicate failure");
            closed[e] = 1;
            hidden.push_back(e);
        }
        end_record(input);
    }

    bool inspect(int edge, bool remote) {
        const auto &link = g.links.at(edge);
        bool incident = link.u == pos || link.v == pos;
        if (remote == incident || pos == target) throw std::logic_error("invalid observation");
        if (remote) checks.emplace_back(pos, edge);
        return !closed[edge];
    }

    void move(int edge) {
        if (pos == target || closed.at(edge)) throw std::logic_error("unavailable move");
        for (auto j = g.offset[pos]; j < g.offset[pos+1]; ++j) {
            const auto &a = g.adj[j];
            if (a.edge == edge && a.outgoing) {
                cost += g.links[edge].cm;
                steps.push_back(edge);
                pos = a.v;
                return;
            }
        }
        throw std::logic_error("direction or continuity violation");
    }

    void report(Number id, bool complete) const {
        if (complete != (pos == target)) throw std::logic_error("arrival mismatch");
        std::cout << id << ' ';
        if (complete) std::cout << cost;
        else std::cout << -1;
        std::cout << ' ' << steps.size();
        for (int e : steps) std::cout << ' ' << e;
        std::cout << ' ' << checks.size();
        for (auto [u, e] : checks) std::cout << ' ' << u << ' ' << e;
        std::cout << '\n' << std::flush;
        if (!std::cout) throw std::runtime_error("output write failed");
    }
};

}  // namespace

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Number row_number = 0;
    try {
        if (argc != 2) throw std::invalid_argument("usage: runner GRAPH_FILE");
        const Network g = read_graph(argv[1]);
        directed::Traveller traveller(g);
        World world(g);
        std::string line;
        while (std::getline(std::cin, line)) {
            ++row_number;
            std::istringstream row(line);
            Number id = number(row);
            int s = int(number(row, g.n-1));
            int t = int(number(row, g.n-1));
            Number k = number(row);
            int mode = objective(row);
            bool advance = number(row, 1) != 0;
            world.load(s, t, k, row);
            bool complete = traveller.travel(s, t, k, mode, advance,
                [&](int e, bool remote) { return world.inspect(e, remote); },
                [&](int e) { world.move(e); });
            world.report(id, complete);
        }
        if (std::cin.bad()) throw std::runtime_error("error reading requests");
        return 0;
    } catch (const std::exception &error) {
        if (row_number) std::cerr << "request " << row_number << ": ";
        std::cerr << error.what() << '\n';
        return 1;
    }
}
