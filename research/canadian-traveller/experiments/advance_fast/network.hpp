#pragma once

#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace directed {

using Length = std::uint64_t;
using Index = std::vector<int>;
enum Status : unsigned char { unknown, open, blocked };
using Observations = std::vector<Status>;

struct Link {
    int u, v;
    Length cm;
};

struct Incident {
    int v, edge;
    bool outgoing, incoming;
};

struct Network {
    int n;
    Length total = 0;
    std::vector<Link> links;
    std::vector<std::uint32_t> offset;
    std::vector<Incident> adj;

    Network(int vertices, std::vector<Link> edges, const std::vector<unsigned char> &permissions)
        : n(vertices), links(std::move(edges)), offset(std::size_t(n)+1) {
        for (const Link &edge : links) {
            if (edge.u < 0 || edge.v < 0 || edge.u >= n || edge.v >= n || edge.cm == 0)
                throw std::invalid_argument("invalid physical link");
            // Reserve room for all tolls and one relaxation from a settled label.
            if (edge.cm > std::numeric_limits<Length>::max()/4 - total)
                throw std::invalid_argument("total graph length too large");
            total += edge.cm;
            ++offset[edge.u + 1];
            if (edge.v != edge.u) ++offset[edge.v + 1];
        }
        for (int v = 0; v < n; ++v) offset[v+1] += offset[v];
        adj.resize(offset.back());
        auto cursor = offset;
        // Keep all incident links, including incoming-only and disabled ones.
        // Both directed adjacency orders follow increasing physical edge ID.
        for (int i = 0; i < int(links.size()); ++i) {
            const Link &e = links[i];
            bool forward = e.u != e.v && (permissions[i] & 1);
            bool reverse = e.u != e.v && (permissions[i] & 2);
            adj[cursor[e.u]++] = {e.v, i, forward, reverse};
            if (e.u != e.v) adj[cursor[e.v]++] = {e.u, i, reverse, forward};
        }
    }

    int other(int edge, int u) const {
        const auto &link = links.at(edge);
        if (link.u == u) return link.v;
        if (link.v == u) return link.u;
        throw std::logic_error("nonincident edge");
    }
};

// A chain of mandatory links for each vertex. first[u] is the closest
// mandatory link on any simple u-to-target path. following[e] skips to
// the next critical dominator ancestor. A missing link is represented by -1.
struct Mandatory {
    Index first, following;
};

// Iterative LT dominators on reversed permitted arcs. Integer indices
// inside the algorithm are DFS ranks from one. Zero means absent.
class Dominators {
    const Network &g;
    Index rank, vertex, parent, semi, label, ancestor, idom, bucket, next;
    Index path;
    std::vector<std::uint32_t> cursor;

    int number(int t, const Observations &known) {
        std::fill(rank.begin(), rank.end(), 0);
        rank[t] = 1;
        vertex[1] = t;
        cursor[1] = g.offset[t];
        int count = 1;
        for (int i = 1; i;) {
            int u = vertex[i];
            if (cursor[i] == g.offset[u+1]) {
                i = parent[i];
                continue;
            }
            const auto &a = g.adj[cursor[i]++];
            if (!a.incoming || rank[a.v] || known[a.edge] == blocked) continue;
            rank[a.v] = ++count;
            vertex[count] = a.v;
            parent[count] = i;
            cursor[count] = g.offset[a.v];
            i = count;
        }
        return count;
    }

    int best(int v) {
        int x = v;
        path.clear();
        while (ancestor[ancestor[x]]) {
            path.push_back(x);
            x = ancestor[x];
        }
        for (auto it = path.rbegin(); it != path.rend(); ++it) {
            x = *it;
            int a = ancestor[x];
            if (semi[label[a]] < semi[label[x]]) label[x] = label[a];
            ancestor[x] = ancestor[a];
        }
        return label[v];
    }

    void solve(int count, const Observations &known) {
        for (int i = 1; i <= count; ++i) {
            label[i] = semi[i] = i;
            ancestor[i] = bucket[i] = 0;
        }
        for (int w = count; w >= 2; --w) {
            int u = vertex[w];
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.outgoing || !rank[a.v] || known[a.edge] == blocked) continue;
                semi[w] = std::min(semi[w], semi[best(rank[a.v])]);
            }
            next[w] = bucket[semi[w]];
            bucket[semi[w]] = w;
            int p = parent[w];
            ancestor[w] = p;
            for (int v = bucket[p]; v; v = next[v]) {
                int x = best(v);
                idom[v] = semi[x] < semi[v] ? x : p;
            }
            bucket[p] = 0;
        }
        for (int i = 2; i <= count; ++i) {
            if (idom[i] != semi[i]) idom[i] = idom[idom[i]];
        }
    }

    void intervals(int count, Index &tin, Index &end) {
        // Reuse bucket lists for the children of the dominator tree.
        std::fill_n(bucket.begin(), count+1, 0);
        for (int i = 2; i <= count; ++i) {
            next[i] = bucket[idom[i]];
            bucket[idom[i]] = i;
        }
        int timer = 1;
        tin[1] = timer;
        for (int i = 1; i;) {
            int child = bucket[i];
            if (child) {
                bucket[i] = next[child];
                tin[child] = ++timer;
                i = child;
            } else {
                end[i] = timer;
                i = idom[i];
            }
        }
    }

public:
    explicit Dominators(const Network &graph)
        : g(graph), rank(g.n), vertex(g.n+1), parent(g.n+1), semi(g.n+1), label(g.n+1),
          ancestor(g.n+1), idom(g.n+1), bucket(g.n+1), next(g.n+1), cursor(g.n+1) {}

    Mandatory build(int t, const Observations &known) {
        int count = number(t, known);
        solve(count, known);
        // These two work arrays are dead after the immediate dominator pass.
        Index &tin = ancestor;
        Index &end = semi;
        intervals(count, tin, end);
        Mandatory result{Index(g.n, -1), Index(g.links.size(), -1)};
        for (int i = 2; i <= count; ++i) {
            int u = vertex[i], only = -1;
            for (auto j = g.offset[u]; j < g.offset[u+1]; ++j) {
                const auto &a = g.adj[j];
                if (!a.outgoing || known[a.edge] == blocked) continue;
                int v = rank[a.v];
                if (!v || (tin[i] <= tin[v] && tin[v] <= end[i])) continue;
                if (only >= 0) {
                    only = -1;
                    break;
                }
                only = a.edge;
            }
            // Dominator ancestors precede their descendants in DFS order.
            int inherited = result.first[vertex[idom[i]]];
            result.first[u] = only < 0 ? inherited : only;
            if (only >= 0) result.following[only] = inherited;
        }
        return result;
    }
};

}  // namespace directed
