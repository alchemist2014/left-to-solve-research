// Enumerate each signed unit modulo M once and evaluate the three nonkernel branches.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>

int main() {
    for (int m = 4; m <= 23; ++m) {
        const int modulus = (1 << m) + 3;
        std::array<int, 3> best{2 * modulus, 2 * modulus, 2 * modulus};
        std::array<int, 3> witnesses{};
        for (int unit = 1; unit <= modulus / 2; ++unit) {
            if (std::gcd(unit, modulus) != 1) continue;
            std::array<int, 3> head{};
            int tail = 0;
            int residue = unit;
            for (int j = 0; j < m; ++j) {
                const int radius = std::min(residue, modulus - residue);
                if (j < 3) head[j] = radius;
                if (j >= 2) tail = std::max(tail, 2 * radius);
                residue = (2 * residue) % modulus;
            }
            const std::array<int, 3> radii{
                std::max({tail, 2 * head[0], 2 * head[1]}),
                std::max({tail, 2 * head[1], modulus - 2 * head[0], modulus - 2 * head[1]}),
                std::max({tail, modulus - 2 * head[0], modulus - 2 * head[1], modulus - 2 * head[2]})
            };
            for (int branch = 0; branch < 3; ++branch) {
                if (radii[branch] < best[branch]) {
                    best[branch] = radii[branch];
                    witnesses[branch] = unit;
                }
            }
        }
        std::cout << m << ' ' << modulus;
        for (int branch = 0; branch < 3; ++branch)
            std::cout << ' ' << best[branch] << ':' << witnesses[branch];
        std::cout << '\n';
    }
}
