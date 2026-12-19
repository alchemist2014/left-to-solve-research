// Enumerate all normalized Sidon rulers of the given size, span <= bound,
// maximum adjacent gap <= target and all distances 1..target present.
// One representative per reflection orbit, with the smaller end gap first.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>

using Word = std::uint64_t;
struct Bits {
    Word lo, mid, hi;
    // Distances 0..191. All shifts used below are in 1..63.
    Bits up(int g) const {
        return {lo << g, (mid << g) | (lo >> (64-g)),
                (hi << g) | (mid >> (64-g))};
    }
    Bits down(int g) const {
        return {(lo >> g) | (mid << (64-g)),
                (mid >> g) | (hi << (64-g)), hi >> g};
    }
    Bits operator|(Bits b) const { return {lo|b.lo, mid|b.mid, hi|b.hi}; }
};

static Word through(int k) {
    return (~Word{0} >> (63-k)) & ~Word{1};
}

struct Search {
    int n, target, bound;
    Word goal;
    std::array<int, 21> marks{};
    std::uint64_t nodes = 0, count = 0;

    void emit() {
        std::cout << (count++ ? ",\n[" : "[");
        for (int j=0; j<n; ++j) std::cout << (j ? "," : "") << marks[j];
        std::cout << "]";
    }

    // R = last - prefix, D = all positive distances, F forbids the next gap.
    void visit(int p, Bits R, Bits D, Bits F) {
        ++nodes;
        const int r = n-p, last = marks[p-1];
        const Word missing = goal & ~D.lo;
        const int spare = (n*(n-1)-p*(p-1))/2 - std::popcount(missing);
        if (spare < 0 || !missing) return;
        // If x exceeds marks[j]+target then each remaining mark has at
        // least j+1 long distances to the prefix. Also leave r-1 positions.
        const int j = std::min(p-1, spare/r);
        const int cap = std::min(bound-r+1, marks[j]+target) - last;
        if (cap < 1) return;
        Word gaps = through(cap) & ~F.lo;
        if (r == 1) {
            // The smallest distance to the final mark is its adjacent gap.
            const int g = std::countr_zero(missing);
            if (n > 2 && g <= marks[1]) return;
            if (((gaps >> g) & 1) && !(missing & ~(R.lo << g))) {
                marks[p] = last+g;
                emit();
            }
            return;
        }
        while (gaps) {
            const int g = std::countr_zero(gaps);
            gaps &= gaps-1;
            marks[p] = last+g;
            const Bits fresh = R.up(g);
            const Bits nextD = D | fresh;
            // A future distance to an old mark equalling a fresh one
            // would give a future gap from this mark in D as well.
            visit(p+1, fresh | Bits{1,0,0}, nextD, F.down(g) | nextD);
        }
    }
};

int read_number(std::string_view s, int low, int high) {
    int val = 0;
    auto [end, err] = std::from_chars(s.data(), s.data()+s.size(), val);
    if (err != std::errc{} || end != s.data()+s.size() || val<low || val>high)
        throw std::invalid_argument("argument outside supported range");
    return val;
}

int main(int argc, char **argv) try {
    if (argc != 4) throw std::invalid_argument("usage: search N(2..20) T(1..63) B(1..191)");
    const int n = read_number(argv[1], 2, 20);
    const int t = read_number(argv[2], 1, 63);
    const int b = read_number(argv[3], 1, 191);
    Search s{n,t,b,through(t)};
    std::cout << "{\"n\":" << n << ",\"target\":" << t << ",\"bound\":" << b
              << ",\"solutions\":[";
    s.visit(1, {1,0,0}, {}, {});
    std::cout << "],\"nodes\":" << s.nodes << ",\"count\":" << s.count << "}\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 2;
}
