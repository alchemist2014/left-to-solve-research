// Exhaustive verification for all labeled simple graphs on at most seven vertices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
using EdgeTable = std::array<std::array<Mask, 7>, 7>;

struct Cycle {
    Mask edges;
    Mask induced_edges;
    int length;
};

std::vector<Cycle> all_cycles(int n, const EdgeTable &edge) {
    std::vector<Cycle> cycles;
    for (int subset = 1; subset < (1 << n); ++subset) {
        std::vector<int> vertices;
        for (int v = 0; v < n; ++v) {
            if (subset & (1 << v)) vertices.push_back(v);
        }
        const int size = static_cast<int>(vertices.size());
        if (size < 4) continue; // Triangles are chordal and cannot violate the bound.
        Mask induced = 0;
        for (int u : vertices) {
            for (int v : vertices) induced |= edge[u][v];
        }
        do {
            if (vertices[1] > vertices.back()) continue;
            Mask perimeter = 0;
            for (int j = 0; j < size; ++j) {
                perimeter |= edge[vertices[j]][vertices[(j + 1) % size]];
            }
            cycles.push_back({perimeter, induced, size});
        } while (std::next_permutation(vertices.begin() + 1, vertices.end()));
    }
    return cycles;
}

std::set<Mask> extremal_seven(const EdgeTable &edge) {
    std::set<Mask> result;
    for (int singleton = 0; singleton < 7; ++singleton) {
        for (int b = 0; b < 7; ++b) {
            for (int c = b + 1; c < 7; ++c) {
                if (b == singleton || c == singleton) continue;
                Mask graph = edge[singleton][b] | edge[singleton][c];
                for (int u = 0; u < 7; ++u) {
                    if (u != singleton && u != b && u != c) {
                        graph |= edge[singleton][u] | edge[b][u] | edge[c][u];
                    }
                }
                result.insert(graph);
            }
        }
    }
    return result;
}

void verify(int n) {
    EdgeTable edge{};
    int edge_count = 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            edge[u][v] = edge[v][u] = Mask{1} << edge_count++;
        }
    }
    const auto cycles = all_cycles(n, edge);
    const Mask limit = Mask{1} << edge_count;
    int chordal_maximum = 0;
    std::set<Mask> seven_survivors;
    for (Mask graph = 0; graph < limit; ++graph) {
        bool admissible = true;
        bool chordal = true;
        for (const auto &cycle : cycles) {
            if ((graph & cycle.edges) != cycle.edges) continue;
            const int induced = __builtin_popcount(graph & cycle.induced_edges);
            if (induced == cycle.length) chordal = false;
            if (induced >= 2 * cycle.length) {
                admissible = false;
                break;
            }
        }
        if (!admissible) continue;
        const int count = __builtin_popcount(graph);
        if (chordal) chordal_maximum = std::max(chordal_maximum, count);
        if (n == 7 && count >= 14) seven_survivors.insert(graph);
    }
    const int predicted = n == 5 ? 9 : (5 * n - 8) / 2;
    if (chordal_maximum != predicted) throw std::runtime_error("chordal count");
    std::cout << n << " vertices, " << limit << " graphs, chordal maximum "
              << chordal_maximum << '\n';
    if (n == 7) {
        const auto expected = extremal_seven(edge);
        if (expected.size() != 105 || expected != seven_survivors) {
            throw std::runtime_error("seven-vertex base");
        }
        std::cout << "Admissible with at least 14 edges: exactly the 105 labeled "
                     "copies of K_{1,2,4}.\n";
    }
}

int main() {
    for (int n = 2; n <= 7; ++n) verify(n);
}
