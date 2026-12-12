// Alternative order-eight incidence calculation. C++17, GCC bit operations.
#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
using Rows = std::array<int, 9>;
using Columns = std::array<int, 8>;
int triple[70][70][70];
std::vector<int> words;
Rows indices;
Rows masks;
long long tested[10], accepted[10];

// Given a row order, the least tuple of masks is obtained by assigning the
// largest column signatures to the least significant bits. The first row is
// the most significant signature bit. Minimize over row orders.
bool minimal(int n) {
    Rows p{};
    std::iota(p.begin(), p.begin()+n, 0);
    do {
        Columns signature{};
        for (int i = 0; i < n; ++i) for (int j = 0; j < 8; ++j)
            signature[j] = 2*signature[j] + ((masks[p[i]] >> j) & 1);
        std::sort(signature.begin(), signature.end(), std::greater<int>());
        for (int i = 0; i < n; ++i) {
            int word = 0;
            for (int j = 0; j < 8; ++j) word |= ((signature[j] >> (n-i-1)) & 1) << j;
            if (word < masks[i]) return false;
            if (word > masks[i]) break;
        }
    } while (std::next_permutation(p.begin(), p.begin()+n));
    return true;
}

// Encode the least three-row tuple in 24 bits.
int least_triple(int a, int b, int d) {
    int best = 1 << 24;
    std::array<int,3> scan{a,b,d};
    do {
        int x = words[scan[0]], y = words[scan[1]], z = words[scan[2]];
        int counts[8] = {};
        for (int j = 0; j < 8; ++j)
            ++counts[4*((x>>j)&1) + 2*((y>>j)&1) + ((z>>j)&1)];
        int key = 0;
        for (int m = 0; m < 8; ++m) {
            int value = ((m&4) ? 65536 : 0) + ((m&2) ? 256 : 0) + (m&1);
            key = (key << counts[m]) | (value * ((1 << counts[m])-1));
        }
        best = std::min(best, key);
    } while (std::next_permutation(scan.begin(), scan.end()));
    return best;
}

// Traverse the columns, assigning one distinct row at each step.
bool hamilton(const Columns& adj, int start, int u, int left, int pool) {
    if (!left) return (adj[start] & adj[u] & pool) != 0;
    for (int j = left; j; j &= j-1) {
        int v = __builtin_ctz(j);
        for (int z = pool & adj[u] & adj[v]; z; z &= z-1)
            if (hamilton(adj, start, v, left ^ (1 << v), pool ^ (z & -z))) return true;
    }
    return false;
}

bool bad(int chosen, int count, const Columns& adj) {
    int support = 0, min_degree = 10, start = 0;
    for (int j = 0; j < 8; ++j) {
        int degree = __builtin_popcount(adj[j] & chosen);
        if (!degree) continue;
        support |= 1 << j;
        if (degree < min_degree) {
            min_degree = degree;
            start = j;
        }
    }
    int cols = __builtin_popcount(support);
    if (cols > count) return false;
    if (count <= 6 || cols < count) return true;
    if (min_degree < 2) return false; // smaller subsets tested separately
    return hamilton(adj, start, start, support ^ (1 << start), chosen);
}

std::vector<int> subsets[10];
void enumerate(int n, int first, Columns adj) {
    ++tested[n];
    if (n <= 5 && !minimal(n)) return;
    for (int subset : subsets[n])
        if (bad(subset, __builtin_popcount(subset), adj)) return;
    ++accepted[n];
    if (n == 9) return;
    int key = (masks[0] << 16) | (masks[1] << 8) | masks[2];
    for (int x = first; x < 70; ++x) {
        if (n >= 5) {
            bool smaller = false;
            for (int i = 1; i < n && !smaller; ++i) for (int j = 0; j < i; ++j)
                if (triple[indices[j]][indices[i]][x] < key) { smaller = true; break; }
            if (smaller) continue;
        }
        indices[n] = x;
        masks[n] = words[x];
        Columns next = adj;
        for (int j = words[x]; j; j &= j-1) next[__builtin_ctz(j)] |= 1 << n;
        enumerate(n+1, x, next);
    }
}
} // namespace

int main() {
    for (int mask = 0; mask < 256; ++mask)
        if (__builtin_popcount(mask) == 4) words.push_back(mask);
    for (int i = 0; i < 70; ++i) for (int j = i; j < 70; ++j)
        for (int k = j; k < 70; ++k) triple[i][j][k] = least_triple(i,j,k);
    for (int n = 4; n <= 9; ++n) for (int k = std::min(n,8); k >= 4; --k)
        for (int s = 1 << (n-1); s < (1 << n); ++s)
            if (__builtin_popcount(s) == k) subsets[n].push_back(s);
    masks[0] = 15;
    enumerate(1, 0, Columns{1,1,1,1});
    std::cout << "rows tested passed\n";
    for (int n = 1; n <= 9; ++n)
        std::cout << n << ' ' << tested[n] << ' ' << accepted[n] << '\n';
    if (accepted[9]) return 1;
}
