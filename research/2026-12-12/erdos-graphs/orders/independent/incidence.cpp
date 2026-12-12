// Independent column-based check of the balanced obstruction in ORDERS.md.
#include <array>
#include <iostream>
#include <vector>

namespace {
using Masks = std::array<int, 7>;
int b;
long long tested, exceptional, survived, extensions, unrestricted;
std::vector<int> rows;

// Start at column zero. Each step uses one fresh column and one fresh row.
bool cycle(const Masks& col, int u, int left, int pool) {
    if (!left) return (col[0] & col[u] & pool) != 0;
    for (int j = left; j; j &= j-1) {
        int v = __builtin_ctz(j);
        for (int z = pool & col[u] & col[v]; z; z &= z-1)
            if (cycle(col, v, left ^ (1 << v), pool ^ (z & -z))) return true;
    }
    return false;
}

bool escapes(const Masks& mask) {
    Masks col{};
    const int all = (1 << b) - 1;
    for (int i = 0; i < b; ++i)
        for (int k = mask[i]; k; k &= k-1)
            col[__builtin_ctz(k)] |= 1 << i;
    for (int j = 0; j < b; ++j)
        if (__builtin_popcount(col[j]) < 2) return false;
    if (cycle(col, 0, all-1, all)) return false;
    // If s columns touch at most s rows, the b-s complementary columns
    // contain the entire support of at least b-s remaining rows.
    for (int s = 1; s < all; ++s) {
        int touched = 0;
        for (int z = s; z; z &= z-1) touched |= col[__builtin_ctz(z)];
        if (__builtin_popcount(touched) <= __builtin_popcount(s)) return false;
    }
    return true;
}

void process(Masks mask) {
    ++tested;
    if (!escapes(mask)) return;
    ++exceptional;
    if (b < 7) {
        ++survived;
        return;
    }
    for (int x : rows) {
        if (x >= mask[b-1]) ++extensions;
        ++unrestricted;
        int i = b-1;
        for (; i >= 0; --i) {
            Masks copy(mask);
            copy[i] = x;
            if (!escapes(copy)) break;
        }
        if (i < 0) ++survived;
    }
}

void enumerate(int a, int start, Masks m) {
    if (a == b) {
        process(m);
        return;
    }
    for (int v : rows) if (v >= start) {
        m[a] = v;
        enumerate(a+1, v, m);
    }
}
} // namespace

int main() {
    std::cout << "columns tested exceptional_prefixes extensions survivors unrestricted\n";
    for (b = 4; b <= 7; ++b) {
        rows.clear();
        for (int i = 0; i < (1 << b); ++i)
            if (__builtin_popcount(i) == 4) rows.push_back(i);
        tested = exceptional = survived = unrestricted = extensions = 0;
        Masks m{15};
        enumerate(1, 15, m);
        std::cout << b << ' ' << tested << ' ' << exceptional << ' ' << extensions
                  << ' ' << survived << ' ' << unrestricted << std::endl;
        if (survived) return 1;
    }
}
