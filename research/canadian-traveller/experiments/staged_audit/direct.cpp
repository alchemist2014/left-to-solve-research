// Independent multiple-choice knapsack. At exact spend q retain the smallest
// sum of lengths over the processed trips and count all choices attaining it.
// Only the count may saturate. A saturated value prints as '*' (undetermined).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

using Cost = std::int64_t;
using Count = std::uint64_t;
constexpr Cost INF = std::numeric_limits<Cost>::max();
constexpr Count UNKNOWN = std::numeric_limits<Count>::max();
constexpr int MAX_TRIPS = 10000;
constexpr int MAX_PRICE = 1000000;

struct Item {
    Cost length = INF;
    Count count = 0;
    void consider(Cost value, Count ways) {
        if (value < length) {
            length = value;
            count = ways;
        } else if (value == length) {
            count = (UNKNOWN - count <= ways) ? UNKNOWN : count + ways;
        }
    }
};

Cost read(Cost lo, Cost hi) {
    Cost v;
    if (!(std::cin >> v) || v < lo || v > hi) throw std::runtime_error("bad knapsack input");
    return v;
}

int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const int n = int(read(1, MAX_TRIPS));
    std::vector<Item> dp(1, Item{0, 1}), next;
    for (int i = 0; i < n; ++i) {
        int k = int(read(1, MAX_PRICE + 1));
        int q = -1, cap = MAX_PRICE - (int(dp.size()) - 1);
        Cost d = (INF - 1) / n + 1;
        std::vector<std::pair<int, Cost>> row;
        for (int j = 0; j < k; ++j) {
            q = int(read(q + 1, cap));
            d = read(1, d - 1);
            row.emplace_back(q, d);
        }
        next.assign(dp.size() + q, Item{});
        for (auto [price, length] : row) {
            for (size_t used = 0; used < dp.size(); ++used) {
                if (dp[used].count)
                    next[used + price].consider(dp[used].length + length, dp[used].count);
            }
        }
        next.swap(dp);
    }
    std::string rest;
    if (std::cin >> rest || !std::cin.eof()) throw std::runtime_error("trailing input");
    Item best;
    for (size_t i = 0; i < dp.size(); ++i) {
        best.consider(dp[i].length, dp[i].count);
        std::cout << i << ' ';
        if (!best.count) std::cout << "-1 0";
        else {
            std::cout << best.length << ' ';
            if (best.count == UNKNOWN) std::cout << '*';
            else std::cout << best.count;
        }
        std::cout << '\n';
    }
    return !std::cout.flush();
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
