// Independent cut enumeration from terminal dominators and direct reachability.
// This executable does not use the singleton hints or a residual network.
#include "../access/cuts_io.hpp"
#include "../advance_fast/network.hpp"

namespace {
using namespace access_study;
using directed::Network;
using directed::Dominators;
using directed::Mandatory;
using directed::Observations;
using Mask = std::uint64_t;

Network graph(const Input &in, bool transpose) {
    std::vector<directed::Link> edges;
    std::vector<unsigned char> permissions;
    for (auto [u, v, mask] : in.links) {
        if (transpose) std::swap(u,v);
        edges.push_back({u,v,1});
        permissions.push_back(static_cast<unsigned char>(mask));
    }
    return Network(in.n, std::move(edges), permissions);
}

// Collect paths from all terminals to one root. Together with a second pass
// in the transpose they support all original trips. A cut must meet this set.
void support(const Network &g, const Input &in, std::set<int> &used) {
    int root = in.sites.begin()->second;
    List back(g.n, -1), queue{root};
    for (std::size_t i = 0; i < queue.size(); ++i) {
        int x = queue[i];
        for (auto j = g.offset[x]; j < g.offset[x+1]; ++j) {
            const auto &a = g.adj[j];
            if (a.incoming && a.v != root && back[a.v] < 0) {
                back[a.v] = a.edge;
                queue.push_back(a.v);
            }
        }
    }
    for (auto [key, vertex] : in.sites) {
        int x = vertex;
        while (x != root) {
            int e = back[x];
            require(e >= 0, "initial disconnection");
            used.insert(e);
            x = g.other(e,x);
        }
    }
}

// Classify terminal losses after deleting two globally noncritical chains.
// Kosaraju order visits source components before their successors. Flood
// each component backwards and inherit origins from earlier components.
void classify(const Network &g, const Input &in, Pair removed,
              std::map<Pair, Result> &result) {
    const auto [e,f] = removed;
    List order, stack, component(g.n, -1);
    auto pos = g.offset;
    for (int root = 0; root < g.n; ++root) {
        if (component[root] != -1) continue;
        stack.push_back(root);
        component[root] = -2;
        while (!stack.empty()) {
            int u = stack.back();
            if (pos[u] == g.offset[u+1]) {
                stack.pop_back();
                order.push_back(u);
                continue;
            }
            const auto &a = g.adj[pos[u]++];
            if (!a.outgoing || a.edge == e || a.edge == f || component[a.v] != -1)
                continue;
            component[a.v] = -2;
            stack.push_back(a.v);
        }
    }
    std::vector<Mask> sites(g.n), origins;
    int bit = 0;
    for (auto [key, v] : in.sites) sites[v] = Mask(1) << bit++;
    for (auto p = order.rbegin(); p != order.rend(); ++p) {
        if (component[*p] >= 0) continue;
        int label = int(origins.size());
        component[*p] = label;
        stack.push_back(*p);
        Mask reached = 0;
        while (!stack.empty()) {
            int u = stack.back();
            stack.pop_back();
            reached |= sites[u];
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.incoming || a.edge == e || a.edge == f) continue;
                int other = component[a.v];
                if (other < 0) {
                    component[a.v] = label;
                    stack.push_back(a.v);
                } else if (other < label) {
                    reached |= origins[other];
                }
            }
        }
        origins.push_back(reached);
    }
    bool any = false;
    for (auto [s,u] : in.sites) {
        for (auto [t,v] : in.sites) {
            if (!(origins[component[v]] & sites[u])) {
                result.at({s,t}).doubles.push_back(removed);
                any = true;
            }
        }
    }
    require(any, "claimed double cut leaves every pair connected");
}

List critical(const Mandatory &row, int s) {
    List ids;
    for (int e = row.first[s]; e >= 0; e = row.following[e]) {
        require(ids.size() < row.following.size(), "cycle among dominators");
        ids.push_back(e);
    }
    std::sort(ids.begin(), ids.end());
    return ids;
}

void audit(const Input &in) {
    Network g = graph(in, false), reverse = graph(in, true);
    Dominators direct(g), backward(reverse);
    Observations known(g.links.size(), directed::unknown);
    std::set<int> used, singles;
    std::map<Pair, Result> output;
    support(g, in, used);
    support(reverse, in, used);
    for (auto [t,v] : in.sites) {
        auto row = direct.build(v, known);
        for (auto [s,u] : in.sites) {
            if (s == t) continue;
            auto &ids = output[{s,t}].singles;
            ids = critical(row,u);
            singles.insert(ids.begin(), ids.end());
        }
    }
    // A singleton for one trip may be part of a minimal pair for a
    // different trip. Inspect those deletions at every destination.
    for (int e : singles) {
        require(used.count(e), "singleton missing from support");
        known[e] = directed::blocked;
        for (auto [t,v] : in.sites) {
            auto row = direct.build(v, known);
            for (auto [s,u] : in.sites) {
                if (s == t) continue;
                auto &data = output.at({s,t});
                const auto &one = data.singles;
                if (std::binary_search(one.begin(), one.end(), e)) continue;
                for (int f : critical(row,u)) {
                    if ((f < e && singles.count(f)) ||
                        std::binary_search(one.begin(), one.end(), f)) continue;
                    data.doubles.emplace_back(std::min(e,f), std::max(e,f));
                }
            }
        }
        known[e] = directed::unknown;
    }
    // Otherwise both deletions separately preserve every trip. The pair
    // must sever a path to or from a fixed terminal. Identify the candidates,
    // then classify each on the entire graph with both chains absent.
    std::set<Pair> candidates;
    int root = in.sites.begin()->second;
    for (int e : used) {
        if (singles.count(e)) continue;
        known[e] = directed::blocked;
        for (auto *solver : {&direct, &backward}) {
            auto row = solver->build(root,known);
            for (auto [s,u] : in.sites)
                for (int f : critical(row,u))
                    if (!singles.count(f))
                        candidates.emplace(std::min(e,f),std::max(e,f));
        }
        known[e] = directed::unknown;
    }
    for (auto key : candidates) classify(g,in,key,output);
    for (auto &[request,data] : output) {
        auto &tuples = data.doubles;
        std::sort(tuples.begin(), tuples.end());
        require(std::adjacent_find(tuples.begin(), tuples.end()) == tuples.end(),
                "duplicate double cut");
        write(request,data);
    }
}
}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        audit(access_study::Input());
        std::cout.flush();
        access_study::require(bool(std::cout), "output error");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "cut audit: " << e.what() << '\n';
        return 1;
    }
}
