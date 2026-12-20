// All inclusion-minimal one- and two-chain losses, separately for each trip.
// A physical chain has a signed integral flow, with asymmetric bounds.
#include "cuts_io.hpp"

namespace {
using namespace access_study;

struct Arc {
    int v;
    int sign;  // +/- (chain ID + 1), positive in stored direction
};
struct Path {
    List vertices;
    List directed;
};

int id(int sign) { return (sign > 0 ? sign : -sign) - 1; }

class Solver {
    const Input &in;
    std::vector<std::vector<Arc>> adj;
    List flow, capacity, work, parent;

    bool residual(int sign) const {
        int e = id(sign);
        int cap = (in.links[e].mask & (sign > 0 ? 1 : 2)) ? capacity[e] : 0;
        return (sign > 0 ? flow[e] : -flow[e]) < cap;
    }

    void add(const Path &path, int amount) {
        for (int sign : path.directed) flow[id(sign)] += sign > 0 ? amount : -amount;
    }

    // Extract either a unit augmenting path or one unit of the existing flow.
    Path take(int s, int t, bool augment) {
        std::fill(parent.begin(), parent.end(), 0);
        work.clear();
        work.push_back(s);
        for (std::size_t p = 0; p < work.size() && !parent[t]; ++p) {
            int u = work[p];
            for (auto [v, sign] : adj[u]) {
                if (v == s || parent[v]) continue;
                bool available = augment ? residual(sign)
                                         : (sign > 0 ? flow[id(sign)] : -flow[id(sign)]) > 0;
                if (!available) continue;
                work.push_back(v);
                parent[v] = sign;
            }
        }
        require(parent[t] != 0, "no path in required direction");
        Path path;
        path.vertices.push_back(t);
        for (int v = t; v != s;) {
            int sign = parent[v];
            path.directed.push_back(sign);
            const auto &edge = in.links[id(sign)];
            v = sign > 0 ? edge.u : edge.v;
            path.vertices.push_back(v);
        }
        std::reverse(path.vertices.begin(), path.vertices.end());
        std::reverse(path.directed.begin(), path.directed.end());
        add(path, augment ? 1 : -1);
        return path;
    }

    // Residual reachability along a flow path is a prefix. Traverse the
    // reversed residual network from its vertices, last to first.
    List ranks(const Path &path) {
        List result(in.n, -1);
        for (int i = int(path.vertices.size())-1; i >= 0; --i) {
            int root = path.vertices[i];
            if (result[root] != -1) continue;
            work.clear();
            work.push_back(root);
            result[root] = i;
            while (!work.empty()) {
                int u = work.back();
                work.pop_back();
                for (auto [v, sign] : adj[u]) {
                    if (result[v] == -1 && residual(-sign)) {
                        result[v] = i;
                        work.push_back(v);
                    }
                }
            }
        }
        return result;
    }

    List eligible(const Path &path, const List &own) const {
        List indices;
        for (int i = 0; i < int(path.directed.size()); ++i) {
            if (capacity[id(path.directed[i])] == 1 && own[path.vertices[i]] == i)
                indices.push_back(i);
        }
        return indices;
    }
public:
    explicit Solver(const Input &source)
        : in(source), adj(in.n), flow(in.links.size()), capacity(flow.size()), parent(in.n) {
        for (int e = 0; e < int(in.links.size()); ++e) {
            const auto &edge = in.links[e];
            adj[edge.u].push_back({edge.v, e + 1});
            adj[edge.v].push_back({edge.u, -e - 1});
        }
    }

    Result solve(int s, int t, const List &hint) {
        Result out;
        std::fill(flow.begin(), flow.end(), 0);
        std::fill(capacity.begin(), capacity.end(), 1);
        Path one = take(s, t, true);
        for (int i : eligible(one, ranks(one)))
            out.singles.push_back(id(one.directed[i]));
        std::sort(out.singles.begin(), out.singles.end());
        require(out.singles == hint, "single-cut mismatch");

        // Forbid a singleton in a cut of weight two without removing it
        // from the physical graph. Retain the first unit of flow.
        for (int e : out.singles) capacity[e] = 3;
        take(s, t, true);
        Path a = take(s, t, false), b = take(s, t, false);
        std::fill(flow.begin(), flow.end(), 0);  // discard any circulation
        add(a, 1);
        add(b, 1);
        List ra = ranks(a), rb = ranks(b);
        List left = eligible(a, ra), right = eligible(b, rb);

        // A cut uses one saturated unit chain on each path. Neither tail
        // may reach either head. Cross ranks are nondecreasing along a path.
        std::size_t low = 0, high = 0;
        for (int i : left) {
            while (low < right.size() && right[low] < rb[a.vertices[i]]) ++low;
            while (high < right.size() && ra[b.vertices[right[high]]] <= i) ++high;
            for (std::size_t h = low; h < high; ++h) {
                int e = id(a.directed[i]), f = id(b.directed[right[h]]);
                require(e != f, "repeated unit-capacity chain");
                if (e > f) std::swap(e, f);
                out.doubles.emplace_back(e, f);
            }
        }
        std::sort(out.doubles.begin(), out.doubles.end());
        return out;
    }
};
}  // namespace

int main() {
    using namespace access_study;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        Input in;
        Solver solver(in);
        for (const auto &[trip, hint] : in.hints)
            write(trip, solver.solve(in.sites.at(trip.first), in.sites.at(trip.second), hint));
        std::cout.flush();
        access_study::require(bool(std::cout), "output error");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "access cuts: " << e.what() << '\n';
        return 1;
    }
}
