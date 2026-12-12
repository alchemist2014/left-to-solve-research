// Bipartite obstruction in the A400041 proof. Compile as C++17.
#include <array>
#include <iostream>
#include <vector>

namespace {
using Rows = std::array<int, 8>;
int b; // number of columns and initial number of rows
std::vector<int> masks;
long long tested, exceptions, extensions, survivors;

// Place a different column at each step between consecutive rows of a cycle.
bool alternating(const Rows& rows, int u, int used, int cols) {
    if (used == (1 << b) - 1)
        return (rows[u] & rows[0] & ~cols) != 0;
    for (int i = 0; i < b; ++i) {
        if (used & (1 << i)) continue;
        int next = rows[u] & rows[i] & ~cols;
        for (; next; next &= next - 1)
            if (alternating(rows, i, used | (1 << i), cols | (next & -next))) return true;
    }
    return false;
}

bool escapes(const Rows& rows) {
    // A column of degree <= 1 would leave b-1 rows on at most b-1 columns.
    for (int j = 0; j < b; ++j) {
        int degree = 0;
        for (int i = 0; i < b; ++i) degree += (rows[i] >> j) & 1;
        if (degree < 2) return false;
    }
    if (alternating(rows, 0, 1, 0)) return false;
    for (int s = 1; s < (1 << b) - 1; ++s) {
        int hits = 0;
        for (int j = 0; j < b; ++j)
            if (s & (1 << j)) hits |= rows[j];
        if (__builtin_popcount(hits) <= __builtin_popcount(s)) return false;
    }
    return true;
}

void test(const Rows& rows) {
    ++tested;
    if (!escapes(rows)) return;
    ++exceptions;
    if (b < 7) {
        ++survivors;
        return;
    }
    // All seven-row deletions of an eight-row example must escape.
    for (int last : masks) {
        if (last < rows[6]) continue;
        ++extensions;
        bool ok = true;
        for (int i = 0; i < b; ++i) {
            Rows changed = rows;
            changed[i] = last;
            if (!escapes(changed)) { ok = false; break; }
        }
        if (ok) ++survivors;
    }
}

void generate(Rows& rows, int i, int start) {
    if (i == b) { test(rows); return; }
    for (int j = start; j < int(masks.size()); ++j) {
        rows[i] = masks[j];
        generate(rows, i+1, j);
    }
}
} // namespace

int main() {
    std::cout << "columns tested exceptional_prefixes extensions survivors\n";
    for (b = 4; b <= 7; ++b) {
        masks.clear();
        for (int m = 0; m < (1 << b); ++m)
            if (__builtin_popcount(m) == 4) masks.push_back(m);
        tested = exceptions = extensions = survivors = 0;
        Rows rows{};
        rows[0] = 15; // Permute columns so that one row has this minimum mask.
        generate(rows, 1, 0);
        std::cout << b << ' ' << tested << ' ' << exceptions << ' '
                  << extensions << ' ' << survivors << std::endl;
        if (survivors) return 1;
    }
}
