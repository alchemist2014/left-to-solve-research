// Alternative implementation for ORDERS.md. Masks use at most 18 vertex bits.
#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <stdexcept>
#include <vector>

namespace {
static_assert(std::numeric_limits<unsigned>::digits == 32);
int pop(int x) { return __builtin_popcount(x); }
int hi(int x) { return 31 - __builtin_clz(x); } // x is nonzero
using Masks = std::vector<int>;
using Graph = std::array<int, 18>;
int c, n;
std::set<Masks> simple[8];

// A connected graph can shed a leaf of any spanning tree and remain connected.
// Add one vertex to a smaller representative, then minimize over all labelings.
void build(int max_order) {
    simple[1].insert(Masks{0});
    for (int z = 2; z <= max_order; ++z) {
        for (const auto& f : simple[z-1]) for (int m = 1; m < (1 << (z-1)); ++m) {
            Masks h(f);
            h.push_back(m);
            for (int i = 0; i < z-1; ++i) if ((m >> i) & 1) h[i] |= 1 << (z-1);
            Masks p(z);
            std::iota(p.begin(), p.end(), 0);
            Masks best = h;
            do {
                Masks r(z);
                for (int i = 0; i < z; ++i)
                    for (int j = 0; j < z; ++j)
                        if ((h[i] >> j) & 1) r[p[i]] |= 1 << p[j];
                best = std::min(best, r);
            } while (std::next_permutation(p.begin(), p.end()));
            simple[z].insert(best);
        }
    }
}

struct Part {
    Masks edges, site;
    int mass;
};
std::vector<Part> pieces;
int turn(int mask, int step) {
    step = (step+c) % c;
    return int(((static_cast<long long>(mask) << step) | (mask >> (c-step))) & ((1 << c)-1));
}

// For fixed start u, dp[s] is the set of endpoints attainable on exactly s.
std::vector<Masks> path_lengths(const Masks& adj) {
    int r = int(adj.size());
    std::vector<Masks> len(r, Masks(r));
    for (int u = 0; u < r; ++u) {
        int dp[256] = {};
        dp[1 << u] = 1 << u;
        for (int s = 1; s < (1 << r); ++s) {
            for (int v = 0; v < r; ++v) if ((dp[s] >> v) & 1) {
                len[u][v] = std::max(len[u][v], pop(s));
                for (int w = 0; w < r; ++w)
                    if (((adj[v] & ~s) >> w) & 1) dp[s | (1 << w)] |= 1 << w;
            }
        }
    }
    return len;
}

// A set with no site and at most one outside neighbor would be separated.
bool passes_cuts(const Masks& adj, const Masks& hit) {
    int r = int(adj.size());
    int sites = 0;
    for (int m : hit) sites |= m;
    if (pop(sites) < 2) return false;
    for (int s = 1; s < (1 << r); ++s) {
        int nei = 0, attached = 0;
        for (int j = 0; j < r; ++j) if ((s >> j) & 1) {
            nei |= adj[j];
            attached |= hit[j];
        }
        if (!attached && pop(nei & ~s) < 2) return false;
    }
    return true;
}

void add_parts(const Masks& adj) {
    int r = int(adj.size()), e = 0;
    for (int x : adj) e += pop(x);
    e /= 2;
    if ((r == 6 && e >= 12) || (r == 5 && e == 10)) return;
    if (r == 8 && e > 17) return;
    auto len = path_lengths(adj);
    if (r == 8) {
        // This part is the whole exterior for n=18,c=10, so needs >=28 edges.
        // Some vertex u has two sites (17+8 < 28). Every vertex w with
        // a site has all u-w paths on at most four vertices.
        bool possible = false;
        for (int u = 0; u < r; ++u) {
            int upper = e;
            bool eligible = true;
            for (int v = 0; v < r; ++v) {
                if (len[u][v] <= 4) upper += 5;
                else if (pop(adj[v]) < 4) eligible = false;
            }
            if (upper >= 28 && eligible) possible = true;
        }
        if (!possible) return;
    }
    Masks choices;
    for (int m = 0; m < (1 << c); ++m)
        if (!(turn(m, 1) & m)) choices.push_back(m);
    Masks hit(r);
    std::function<void(int,int)> visit = [&](int i, int cost) {
        if (i == r) {
            if (n >= 17 && cost <= 3*r) return;
            if (!passes_cuts(adj, hit)) return;
            if (c <= 9 && r >= 4) throw std::runtime_error("short cycle lemma failed");
            pieces.push_back({adj, hit, cost});
            return;
        }
        int deny = 0;
        for (int j = 0; j < i; ++j)
            for (int k = 1; k <= std::min(len[i][j], c/2); ++k)
                deny |= turn(hit[j], k) | turn(hit[j], -k);
        for (int m : choices) if (!(m & deny) && pop(m) + pop(adj[i]) >= 4) {
            hit[i] = m;
            visit(i+1, cost+pop(m));
        }
    };
    visit(0, e);
}

// The bare polygon contains no bad cycle. Start each other cycle at its
// highest exterior vertex, summing all induced degrees whenever it closes.
bool find_cycle(const Graph& g, int root, int v, int used) {
    if ((g[v] >> root) & 1) {
        int len = pop(used);
        if (len > c) return true;
        if (len >= 5) {
            int t = 0;
            for (int a = used; a; a ^= 1 << hi(a)) t += pop(g[hi(a)] & used);
            if (t >= 4*len) return true;
        }
    }
    int cand = g[v] & ~used & ((1 << root)-1);
    while (cand) {
        int j = hi(cand);
        cand ^= 1 << j;
        if (find_cycle(g, root, j, used | (1 << j))) return true;
    }
    return false;
}

// A chord cannot occur if a path already exists with >= c-1 interior vertices.
bool ruled(const Graph& g, int v, int target, int available, int need) {
    if (need <= 0 && ((g[v] >> target) & 1)) return true;
    for (int z = g[v] & available; z; z ^= 1 << hi(z)) {
        int w = hi(z);
        if (ruled(g, w, target, available ^ (1 << w), need-1)) return true;
    }
    return false;
}

// Given three external masks 6,6,5 on six columns, try all 20^3 possible
// triples from the three forced rows. The unique missing column can be
// labeled 5. A full third external row can be reduced to these same five.
bool dense_ok() {
    Masks triples;
    for (int m = 0; m < 64; ++m) if (pop(m) == 3) triples.push_back(m);
    for (int x : triples) for (int y : triples) for (int z : triples) {
        int row[] = {63, 63, 31, x, y, z};
        bool found = false;
        // Test a five-row cycle selecting two of the three forced rows.
        for (int i = 3; i <= 5 && !found; ++i) for (int j = i+1; j <= 5 && !found; ++j) {
            int order[] = {0, 1, 2, i, j};
            for (int cols = 0; cols < 64 && !found; ++cols) {
                if (pop(cols) != 5) continue;
                int e = 0;
                for (int r : order) e += pop(row[r] & cols);
                if (e < 20) continue;
                // Match each pair of cyclically consecutive rows to a different column.
                do {
                    // Use a list of reachable masks. 6 columns have 64 subsets.
                    bool reachable[64] = {true};
                    for (int m = 0; m < 64; ++m) if (reachable[m] && m != cols) {
                        int t = pop(m);
                        int options = row[order[t]] & row[order[(t+1)%5]] & cols & ~m;
                        for (int a = options; a; a &= a-1) reachable[m | (a & -a)] = true;
                    }
                    if (reachable[cols]) { found = true; break; }
                } while (std::next_permutation(order+1, order+5));
            }
        }
        if (!found) return false;
    }
    return true;
}

long long dense_rows;
long long totals[3];
Graph graph;

// Seek a forced independent set containing all exterior vertices. Its
// complement will be a small enough cover in every valid completion.
void test() {
    ++totals[0];
    for (int r = n-1; r >= c; --r)
        if (find_cycle(graph, r, r, 1 << r)) return;
    ++totals[1];
    int polygon = (1 << c)-1, sites = 0;
    for (int r = c; r < n; ++r) sites |= graph[r];
    if (sites & ~polygon) {
        ++totals[2];
        return;
    }
    int extra = c - std::min(n/2, n == 18 ? 8 : n >= 15 ? 7 : 6);
    int available = polygon ^ sites;
    for (int s = available; s; s = (s-1) & available) {
        if (pop(s) != extra) continue;
        bool ok = true;
        for (int a = s; a; a &= a-1)
            if (graph[__builtin_ctz(a)] & s) ok = false;
        for (int a = s; a && ok; a ^= 1 << hi(a)) {
            int x = hi(a);
            for (int b = a ^ (1 << x); b; b ^= 1 << hi(b)) {
                int y = hi(b);
                if (!ruled(graph, x, y, ((1 << n)-1) ^ (1 << x) ^ (1 << y), c-1)) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) return;
    }
    if (n == 17 && c == 14 && pop(sites) == 6) {
        int full = 0, min_row = 6;
        for (int i = c; i < n; ++i) {
            if (graph[i] == sites) ++full;
            min_row = std::min(min_row, pop(graph[i]));
        }
        if (full >= 2 && min_row >= 5) {
            int forced = 0;
            for (int a = available; a; a &= a-1) {
                int v = __builtin_ctz(a);
                int possible = 0;
                for (int b = available ^ (1 << v); b; b &= b-1) {
                    int w = __builtin_ctz(b);
                    if ((graph[v] & (1 << w)) ||
                        !ruled(graph, v, w, ((1 << n)-1) ^ (1 << v) ^ (1 << w), c-1))
                        ++possible;
                    if (possible >= 2) break;
                }
                if (possible <= 1) ++forced;
            }
            if (forced >= 3) { ++dense_rows; return; }
        }
    }
    ++totals[2];
}

// For order 18 only, sort singleton masks largest first. The largest
// among all singletons and cyclic shifts is maximal under its own shifts.
bool maximal_rotation(int m) {
    for (int k = 1; k < c; ++k) if (turn(m, k) > m) return false;
    return true;
}

void put(int start, int end, int budget) {
    if (n == 18 && budget > (n-end)*(c/2)) return;
    if (end == n) {
        if (budget <= 0) test();
        return;
    }
    for (int j = start; j < int(pieces.size()); ++j) {
        const auto& p = pieces[j];
        int r = int(p.edges.size());
        if (r + end > n) {
            if (n == 18) break;
            continue;
        }
        if (n == 18 && end == c && r == 1 && !maximal_rotation(p.site[0])) continue;
        for (int t = 0; t < r; ++t) {
            graph[end+t] = (p.edges[t] << end) | p.site[t];
            for (int a = p.site[t]; a; a &= a-1)
                graph[__builtin_ctz(a)] |= 1 << (end+t);
        }
        // A new obstruction in a partial graph has a highest vertex in the
        // newly added component. Later vertices cannot remove that cycle.
        bool cut = false;
        if (n >= 17 && end+r < n)
            for (int root = end+r-1; root >= end; --root)
                if (find_cycle(graph, root, root, 1 << root)) { cut = true; break; }
        if (!cut) put(j, end+r, budget-p.mass);
        for (int t = 0; t < r; ++t)
            for (int a = p.site[t]; a; a &= a-1)
                graph[__builtin_ctz(a)] ^= 1 << (end+t);
    }
}
} // namespace

int main(int argc, char** argv) {
    const bool run17 = argc == 2 && std::string(argv[1]) == "17";
    const bool run18 = argc == 2 && std::string(argv[1]) == "18";
    const bool extra = run17 || run18;
    if (argc > 1 && !extra) return 2;
    if (run17 && !dense_ok()) return 1;
    const int top = extra ? 7 : 6;
    build(top);
    std::cout << "connected graphs by order";
    for (int r = 1; r <= top; ++r) std::cout << ' ' << simple[r].size();
    std::cout << "\nn c parts tested passed_cycle_test unresolved\n";
    for (n = run18 ? 18 : run17 ? 17 : 9; n <= (run18 ? 18 : run17 ? 17 : 16); ++n) for (c = extra ? 10 : 8; c < n; ++c) {
        pieces.clear();
        for (int r = std::min(top, n-c); r >= 1; --r)
            for (const auto& f : simple[r]) add_parts(f);
        if (run18) {
            if (n-c == 8) {
                for (const auto& f : simple[7]) for (int m = 1; m < 128; ++m) {
                    Masks h(f);
                    h.push_back(m);
                    for (int i = 0; i < 7; ++i) if ((m >> i) & 1) h[i] |= 128;
                    add_parts(h);
                }
            }
            std::sort(pieces.begin(), pieces.end(), [](const Part& a, const Part& b) {
                if (a.site.size() != b.site.size()) return a.site.size() < b.site.size();
                return a.site > b.site;
            });
            for (const auto& p : pieces)
                if (p.mass > int(p.site.size())*(c/2))
                    throw std::runtime_error("part exceeds budget bound");
        }
        for (int i = 0; i < c; ++i)
            graph[i] = turn(1 << i, 1) | turn(1 << i, -1);
        std::fill(totals, totals+3, 0);
        put(0, c, 3*n-6-2*c);
        std::cout << n << ' ' << c << ' ' << pieces.size();
        for (auto v : totals) std::cout << ' ' << v;
        std::cout << std::endl;
        if (totals[2]) return 1;
    }
    if (run17) std::cout << "dense row exclusions " << dense_rows << std::endl;
}
