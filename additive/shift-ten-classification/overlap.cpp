// Compile with c++ -O2 -std=c++17. The checker uses only integer arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = uint32_t;
constexpr int h = 16;
constexpr int W = 1 << h;

// Row-reduced insertion with the lowest nonzero coordinate as pivot.
struct Space {
    std::array<Mask, h + 1> row{};
    void insert(Mask v) {
        while (v) {
            int j = __builtin_ctz(v);
            if (!row[j]) { row[j] = v; return; }
            v ^= row[j];
        }
    }
};

Mask local_zero_coordinates(int d) {
    // All alpha dot (x XOR (x+d) XOR d) must vanish; these vectors are the
    // incoming binary carry digits. The extra bit homogenizes affine maps.
    std::array<Space, 2> states{};
    const Mask one = 1u << h;
    states[0].insert(one);
    for (int i = 0; i < h; ++i) {
        std::array<Space, 2> next{};
        for (int c = 0; c <= 1; ++c) for (int x = 0; x <= 1; ++x) {
            int target = (c + x + ((d >> i) & 1)) / 2;
            for (Mask row : states[c].row) if (row) {
                if (c && (row & one)) row ^= (1u << i);
                next[target].insert(row);
            }
        }
        states = next;
    }
    Mask zeros = 0;
    for (Mask row : states[0].row) zeros |= row;
    zeros &= one - 1;
    // Check the projected span is precisely the coordinate subspace.
    int rank = 0;
    for (Mask row : states[0].row) rank += (row != 0);
    assert(rank == __builtin_popcount(zeros) + 1);
    return zeros;
}

Mask predicted_zeros(int w, int d) {
    if (d <= 0 || d >= w-1) return 0;
    int e = __builtin_ctz(d);
    int J = 31 - __builtin_clz(w-d-1);
    Mask zeros = 0;
    for (int i = e+1; i <= J; ++i) zeros |= 1u << i;
    return zeros;
}

int longest(Mask zeros) {
    int best = 0, current = 0;
    for (int i = 0; i < h; ++i) {
        current = (zeros >> i & 1) ? current + 1 : 0;
        best = std::max(best, current);
    }
    return best;
}

int main() {
    int64_t brute_cases = 0;
    for (int b = 1; b <= 8; ++b) {
        int w = 1 << b;
        for (int d = 1; d < w; ++d) for (int alpha = 0; alpha < w; ++alpha) {
            bool constant = true;
            for (int x = 0; x < w-d; ++x) {
                if (__builtin_parity((x ^ (x+d) ^ d) & alpha)) { constant = false; break; }
            }
            assert(constant == ((alpha & predicted_zeros(w,d)) == 0));
            ++brute_cases;
        }
    }
    std::vector<Mask> restrictions(W+11,0);
    for (int d = 1; d < W; ++d) {
        restrictions[d] = local_zero_coordinates(d);
        assert(restrictions[d] == predicted_zeros(W,d));
    }

    // Enumerate every labeled four-start spacing profile with excess 10.
    // The two even and two odd slacks each sum to 5. Choose their first members.
    int64_t feasible = 0, paired = 0, nonpaired = 0;
    int least = h;
    for (int a = 0; a <= 5; ++a) for (int b = 0; b <= 5; ++b)
        for (int d0 = 0; d0 <= W+5; ++d0) {
            int d1 = W+a-d0, d2 = W+b-d1, d3 = W+5-a-d2;
            if (std::min({d0,d1,d2,d3}) < 0) continue;
            assert(d3+d0 == W+5-b && d0+d1+d2+d3 == 2*W+5);
            ++feasible;
            if ((!d0 && !d2) || (!d1 && !d3)) { ++paired; continue; }
            Mask forced = restrictions[d0] | restrictions[d1] |
                          restrictions[d2] | restrictions[d3];
            int run = longest(forced);
            assert(run >= 7);
            least = std::min(least,run);
            ++nonpaired;
        }

    // Direct group-ring multiplication, no root evaluations. Traverse every
    // subset of the nonzero residues mod each small odd M in Gray-free DFS.
    int64_t masks = 0;
    for (int m = 3; m <= 17; m += 2) {
        Mask full = (1u << m) - 1;
        std::vector<Mask> products{1};
        for (int b = 1; b < m; ++b) {
            size_t old = products.size();
            for (size_t j = 0; j < old; ++j) {
                Mask v = products[j];
                Mask shifted = ((v<<b) | (v>>(m-b))) & full;
                products.push_back(v ^ shifted);
            }
        }
        for (Mask v : products) { assert(v != 0); ++masks; }
    }
    std::cout << "{\n  \"small_direct_mask_gap_cases\": " << brute_cases
              << ",\n  \"h16_gaps_covered_by_affine_digit_automaton\": " << W-1
              << ",\n  \"parity_masks_covered_per_h16_gap\": " << W
              << ",\n  \"four_start_feasible_spacing_profiles\": " << feasible
              << ",\n  \"four_start_paired_profiles\": " << paired
              << ",\n  \"four_start_nonpaired_profiles\": " << nonpaired
              << ",\n  \"least_forced_run_on_nonpaired_four_start_profiles\": " << least
              << ",\n  \"small_odd_quotient_nonzero_factor_sets\": " << masks << "\n}\n";
}
