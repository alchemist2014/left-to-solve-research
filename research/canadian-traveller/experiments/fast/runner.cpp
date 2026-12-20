#include "bridge.hpp"

#include <charconv>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>

namespace {

using bridge::Graph;
using bridge::Mask;
using Number = std::uint64_t;

Number number(std::istream &input, Number maximum = std::numeric_limits<Number>::max()) {
    std::string token;
    if (!(input >> token)) throw std::invalid_argument("missing integer");
    Number value;
    auto end = token.data() + token.size();
    auto parsed = std::from_chars(token.data(), end, value);
    if (parsed.ec != std::errc() || parsed.ptr != end || value > maximum)
        throw std::invalid_argument("invalid or out-of-range unsigned integer");
    return value;
}

void require_end(std::istream &input) {
    std::string trailing;
    if (input >> trailing) throw std::invalid_argument("unexpected extra field");
    if (input.bad()) throw std::runtime_error("input read failed");
}

Graph read_graph(const char *path) {
    std::ifstream input(path);
    std::string line;
    if (!std::getline(input, line)) throw std::invalid_argument("missing graph header");
    std::istringstream header(line);
    int n = int(number(header, std::numeric_limits<int>::max()));
    int m = int(number(header, std::numeric_limits<int>::max()));
    if (!n) throw std::invalid_argument("expected a positive vertex count");
    require_end(header);
    std::vector<bridge::Edge> edges;
    for (int i = 0; i < m; ++i) {
        int u = int(number(input, n - 1));
        int v = int(number(input, n - 1));
        edges.push_back({u, v, number(input)});
    }
    require_end(input);
    return Graph(n, std::move(edges));
}

// The hidden set exists only inside this simulator. Report the observed
// blocked count, including each failed attempt in the action count.
class World {
    const Graph &g;
    int pos, target;
    Mask hidden;
    bool trace;
    boost::multiprecision::cpp_int cost = 0;
    Number blocked = 0, attempts = 0;
    std::vector<int> actions;

public:
    World(const Graph &graph, int s, int t, bool log)
        : g(graph), pos(s), target(t), hidden(g.edges.size()), trace(log) {}

    void load(std::istream &input, int k) {
        int f = int(number(input, k));
        for (int i = 0; i < f; ++i) {
            auto e = number(input, hidden.size() - 1);
            if (hidden[e]) throw std::invalid_argument("duplicate blocked edge");
            hidden[e] = 1;
        }
        require_end(input);
    }

    bool attempt(int e) {
        if (pos == target) throw std::logic_error("attempt after arrival");
        int next = g.other(e, pos);
        bool open = !hidden[e];
        if (trace) actions.push_back(open ? e + 1 : -(e + 1));
        ++attempts;
        if (open) {
            pos = next;
            cost += g.edges[e].length;
        } else ++blocked;
        return open;
    }

    void report(Number id) const {
        if (pos != target) throw std::logic_error("incomplete journey");
        std::cout << id << ' ' << cost << ' ' << blocked << ' ' << attempts;
        for (int action : actions) std::cout << ' ' << action;
        std::cout << '\n' << std::flush;
        if (!std::cout) throw std::runtime_error("output write failed");
    }
};

}  // namespace

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Number line_number = 0;
    try {
        if (argc != 2 && !(argc == 3 && std::string_view(argv[2]) == "--trace"))
            throw std::invalid_argument("usage: runner GRAPH_FILE [--trace]");
        const Graph graph = read_graph(argv[1]);
        bridge::TreeCache cache(graph);
        bridge::Support support(graph);
        std::string line;
        while (std::getline(std::cin, line)) {
            ++line_number;
            std::istringstream input(line);
            Number id = number(input);
            int s = int(number(input, graph.n - 1));
            int t = int(number(input, graph.n - 1));
            int k = int(std::min<Number>(number(input), graph.edges.size()));
            Number seed = number(input);
            World world(graph, s, t, argc == 3);
            world.load(input, k);
            bridge::Traveller traveller(graph, cache, support, s, t, k, seed,
                                         [&](int e) { return world.attempt(e); });
            traveller.navigate();
            world.report(id);
        }
        if (std::cin.bad()) throw std::runtime_error("request read failed");
        return 0;
    } catch (const std::exception &error) {
        if (line_number) std::cerr << "request " << line_number << ": ";
        std::cerr << error.what() << '\n';
        return 1;
    }
}
