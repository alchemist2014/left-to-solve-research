// Exhaust the possible exteriors of a longest cycle. See ORDERS.md for the proof.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Masks = std::vector<int>;
using Graph = std::array<int, 18>;
struct Part {
    Masks adj, hit; // local adjacency and neighbors on the fixed cycle
    int edges;      // internal plus attachment edges
};
int n, c;
std::vector<Part> parts;
std::vector<Masks> connected[9];
long long tested, survived, unresolved;

int size_of(int mask) { return __builtin_popcount(mask); }
int first(int mask) { return __builtin_ctz(mask); } // called only with nonzero masks
int bit(int i) { return 1 << i; }
void add(Graph& g, int u, int v) {
    g[u] |= bit(v);
    g[v] |= bit(u);
}

// Mark vertices reachable from 'seen' without passing through a deleted vertex.
int expand(const Masks& g, int seen, int deleted) {
    const int r = int(g.size());
    for (int k=0; k<r; ++k)
        for (int j=0; j<r; ++j)
            if (seen & bit(j)) seen |= g[j] & ~deleted;
    return seen;
}

void build_connected(int r) {
    std::vector<std::pair<int,int>> edges;
    for (int i=0; i<r; ++i)
        for (int j=0; j<i; ++j) edges.emplace_back(i, j);
    for (int code=0; code<bit(int(edges.size())); ++code) {
        Masks g(r);
        for (int k=0; k<int(edges.size()); ++k) if (code & bit(k)) {
            auto [i,j] = edges[k];
            g[i] |= bit(j);
            g[j] |= bit(i);
        }
        if (size_of(expand(g, 1, 0)) < r) continue;
        // Each unlabeled graph occurs at its lexicographically least labeling.
        Masks perm(r);
        for (int i=0; i<r; ++i) perm[i] = i;
        bool keep = true;
        do {
            Masks h(r);
            for (auto [i,j] : edges) if (g[perm[i]] & bit(perm[j])) {
                h[i] |= bit(j);
                h[j] |= bit(i);
            }
            if (h < g) { keep = false; break; }
        } while (std::next_permutation(perm.begin(), perm.end()));
        if (keep) connected[r].push_back(g);
    }
}

void attach(const Masks& g) {
    const int r = int(g.size());
    int edges = 0;
    for (int m : g) edges += size_of(m);
    edges /= 2;
    if ((r==5 && edges==10) || (r==6 && edges>=12)) return;
    if (r==8 && edges>17) return; // only needed at n=18, by the order-eight theorem
    // Longest simple path in vertices, for each pair of endpoints in the part.
    std::vector<Masks> longest(r, Masks(r));
    for (int i=0; i<r; ++i) {
        auto path = [&](auto&& self, int u, int visited) -> void {
            longest[i][u] = std::max(longest[i][u], size_of(visited));
            for (int b=g[u]&~visited; b; b&=b-1)
                self(self, first(b), visited | (b & -b));
        };
        path(path, i, bit(i));
    }
    // At n=18,c=10 a single 8-vertex component must supply >=28 edges.
    // Some vertex i must have >=2 sites. Each attached j must then be
    // reachable from i only by paths of at most four component vertices.
    if (r==8) {
        if (n!=18 || c!=10) throw std::logic_error("unexpected large component");
        bool feasible = false;
        for (int i=0; i<r; ++i) {
            int bound = edges;
            bool ok = true;
            for (int j=0; j<r; ++j) {
                if (longest[i][j]<5) bound += 5;
                else if (size_of(g[j])<4) ok = false;
            }
            if (ok && bound>=28) feasible = true;
        }
        if (!feasible) return;
    }
    std::vector<Masks> choices(r);
    for (int i=0; i<r; ++i) for (int m=0; m<bit(c); ++m) {
        if (size_of(m)+size_of(g[i]) < 4) continue;
        if ((m & (m<<1)) || ((m&1) && (m&bit(c-1)))) continue;
        choices[i].push_back(m);
    }
    Masks hit(r);
    auto assign = [&](auto&& self, int i, int sites, int cost) -> void {
        if (i==r) {
            if (size_of(sites) < 2) return;
            for (int k=0; k<r; ++k) {
                int seen = 0;
                for (int j=0; j<r; ++j) if (k!=j && hit[j]) seen |= bit(j);
                if (size_of(expand(g, seen, bit(k))) < r-1) return;
            }
            if (n<=16 || cost>3*r) parts.push_back({g, hit, cost});
            return;
        }
        for (int m : choices[i]) {
            bool ok = true;
            for (int j=0; j<i && ok; ++j)
                for (int a=m; a && ok; a&=a-1)
                    for (int b=hit[j]; b; b&=b-1) {
                        int gap = std::abs(first(a)-first(b));
                        if (gap && std::min(gap,c-gap) <= longest[i][j]) {
                            ok = false;
                            break;
                        }
                    }
            if (ok) {
                hit[i] = m;
                self(self, i+1, sites|m, cost+size_of(m));
            }
        }
    };
    assign(assign, 0, 0, edges);
}

// Every simple cycle can be traversed from its smallest vertex.
// 'e' counts all edges induced by the current path vertices.
bool bad_cycle(const Graph& g) {
    for (int start=0; start<n; ++start) {
        auto path = [&](auto&& self, int u, int used, int e) -> bool {
            int length = size_of(used);
            if ((g[u]&bit(start)) && length>=3 && (length>c || e>=2*length))
                return true;
            int choices = g[u] & ~used & ~(bit(start)-1);
            for (; choices; choices&=choices-1) {
                int v = first(choices);
                if (self(self, v, used|bit(v), e+size_of(used&g[v]))) return true;
            }
            return false;
        };
        if (path(path, start, bit(start), 0)) return true;
    }
    return false;
}

// A path with at least c edges makes the prospective closing edge impossible.
bool long_path(const Graph& g, int a, int b) {
    auto path = [&](auto&& self, int u, int used) -> bool {
        if ((g[u]&bit(b)) && size_of(used)>=c) return true;
        int choices = g[u] & ~used & ~bit(b);
        for (; choices; choices&=choices-1) {
            int v = first(choices);
            if (self(self, v, used|bit(v))) return true;
        }
        return false;
    };
    return path(path, a, bit(a));
}

Graph base_graph(const Masks& chosen) {
    Graph g{};
    int base = c;
    for (int u=0; u<c; ++u) add(g, u, (u+1)%c);
    for (int j : chosen) {
        const auto& p = parts[j];
        for (int i=0; i<int(p.hit.size()); ++i) {
            for (int b=p.hit[i]; b; b&=b-1) add(g, base+i, first(b));
            for (int b=p.adj[i]; b; b&=b-1) add(g, base+i, base+first(b));
        }
        base += int(p.adj.size());
    }
    return g; // In a partial configuration unused vertices are isolated.
}

long long dense_rows;

void analyze(const Masks& chosen) {
    ++tested;
    Graph g = base_graph(chosen);
    if (bad_cycle(g)) return;
    ++survived;
    Graph upper = g;
    int sites_for_cover = 0;
    if (n==18) {
        // A cover contained in C has to include every attachment site.
        // Restore even impossible chords incident to these sites to save time.
        for (int i=c; i<n; ++i) sites_for_cover |= g[i];
        if ((sites_for_cover>>c) || size_of(sites_for_cover)>8) {
            ++unresolved;
            return;
        }
    }
    for (int i=0; i<c; ++i)
        for (int j=0; j<i; ++j)
            if (!(g[i]&bit(j)) && ((sites_for_cover&(bit(i)|bit(j))) || !long_path(g,i,j)))
                add(upper,i,j);

    // A cover of this supergraph works for every possible completion.
    const int limit = n==18 ? 8 : std::min(n>=15 ? 7 : 6, n/2);
    for (int m=0; m<bit(c); ++m) if (size_of(m)<=limit) {
        int rest = (bit(n)-1)^m;
        bool cover = true;
        for (int z=rest; z; z&=z-1)
            if (upper[first(z)] & rest) { cover=false; break; }
        if (cover) return;
    }
    // Three exterior rows of sizes 6,6,5 on the same six sites force
    // a dense 5-by-5 cycle if three other rows each need >=3 such sites.
    if (n==17 && c==14) {
        int sites = g[c] | g[c+1] | g[c+2];
        int count = 0, complete = 0;
        for (int i=c; i<n; ++i) {
            count += size_of(g[i])>=5;
            complete += g[i]==sites;
        }
        if (!(sites>>c) && size_of(sites)==6 && complete>=2 && count==3) {
            int forced = 0;
            for (int i=0; i<c; ++i)
                if (!(sites&bit(i)) && size_of(upper[i]&~sites)<=1) ++forced;
            if (forced>=3) { ++dense_rows; return; }
        }
    }
    ++unresolved;
}

void run() {
    parts.clear();
    // For c=8,9 use the short-cycle lemma. At n>=17 we start at c=10.
    for (int r=1; r<=std::min(n-c,c<=9 ? 3 : 8); ++r)
        for (const auto& g : connected[r]) attach(g);
    int need = 3*n-7-(2*c-1);
    Masks chosen;
    tested = survived = unresolved = 0;
    // Parts are sorted by order. All multisets, including repetitions, occur.
    // Only for n>=17. Among all oriented numberings of C the least
    // singleton mask can be chosen minimal in its entire dihedral orbit.
    auto leader = [](int mask) {
        for (int dir : {1,-1}) for (int rot=0; rot<c; ++rot) {
            int u = 0;
            for (int i=0; i<c; ++i) if (mask&bit(i)) u |= bit((rot+dir*i+c)%c);
            if (u<mask) return false;
        }
        return true;
    };
    auto combine = [&](auto&& self, int i, int left, int cost) -> void {
        if (!left) {
            if (cost>=need) analyze(chosen);
            return;
        }
        if (n>=17 && chosen.size()>=2 && bad_cycle(base_graph(chosen))) return;
        for (int j=i; j<int(parts.size()); ++j) {
            int order = int(parts[j].adj.size());
            if (order>left) break;
            if (n>=17 && chosen.empty() && order==1 && !leader(parts[j].hit[0])) continue;
            chosen.push_back(j);
            self(self, j, left-order, cost+parts[j].edges);
            chosen.pop_back();
        }
    };
    combine(combine, 0, n-c, 0);
    std::cout << n << ' ' << c << ' ' << parts.size() << ' '
              << tested << ' ' << survived << ' ' << unresolved << std::endl;
}
} // namespace

int main(int argc, char** argv) {
    int extra = 0;
    if (argc==2 && std::string(argv[1])=="17") extra = 17;
    if (argc==2 && std::string(argv[1])=="18") extra = 18;
    if (argc>1 && !extra) return 2;
    std::cout << "connected graphs by order";
    for (int r=1; r<=6; ++r) {
        build_connected(r);
        std::cout << ' ' << connected[r].size();
    }
    std::cout << "\nn c parts tested passed_cycle_test unresolved\n";
    if (extra) {
        // A leaf of a spanning tree can be deleted without disconnecting.
        // Repetitions of isomorphic graphs are harmless.
        for (int k=6; k<extra-10; ++k)
          for (const auto& g : connected[k]) for (int m=1; m<bit(k); ++m) {
            Masks h = g;
            for (int i=0; i<k; ++i) if (m&bit(i)) h[i] |= bit(k);
            h.push_back(m);
            connected[k+1].push_back(h);
        }
        n = extra;
        for (c=10; c<n; ++c) {
            run();
            if (unresolved) return 1;
        }
        std::cout << "dense row exclusions " << dense_rows << std::endl;
        return 0;
    }
    for (n=9; n<=16; ++n) for (c=8; c<n; ++c) {
        run();
        if (unresolved) return 1;
    }
}
