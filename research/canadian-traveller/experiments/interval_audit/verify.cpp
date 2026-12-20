// Solve independently before reading the archived witnesses for each row.
#include "map.hpp"

using namespace interval_audit;

namespace {
std::string fingerprint(const std::string& ordered) {
    unsigned char value[SHA256_DIGEST_LENGTH];
    require(SHA256(reinterpret_cast<const unsigned char*>(ordered.data()), ordered.size(), value),
            "SHA-256 unavailable");
    std::string out;
    constexpr char hex[] = "0123456789abcdef";
    for (auto octet : value) {
        out.push_back(hex[octet >> 4]);
        out.push_back(hex[octet & 15]);
    }
    return out;
}

void compare_ranges(const Solution& short_range, const Solution& long_range) {
    auto low = short_range.scores.front().first;
    auto high = long_range.scores.front().first;
    require(high <= low && (low == 0) == (high == 0) &&
            long_range.base <= short_range.base && long_range.floor <= short_range.floor &&
            long_range.surcharge <= short_range.surcharge, "inconsistent range prices");
    if (!low) require(short_range.scores.front() == long_range.scores.front(), "zero budget changed");
    auto first = short_range.scores.begin(), second = long_range.scores.begin();
    for (int b = low; b <= high + EXTRA; ++b) {
        while (first + 1 != short_range.scores.end() && (first + 1)->first <= b) ++first;
        while (second + 1 != long_range.scores.end() && (second + 1)->first <= b) ++second;
        require(second->second <= first->second, "range increased distance at fixed budget");
    }
}

void check(int s, int t, const Trip& trip, const Pricing& pricing, const Solution& answer) {
    int source, destination, mandatory, surcharge, base, floor, count;
    Dist optimum, range;
    require(bool(std::cin >> source >> destination >> range >> optimum >> mandatory >>
                 surcharge >> base >> floor >> count) && source == s && destination == t &&
            range == pricing.cap && optimum == trip.direct && mandatory == trip.mandatory &&
            surcharge == answer.surcharge && base == answer.base && floor == answer.floor &&
            count == int(answer.scores.size()), "wrong trip, range, counts or frontier size");
    std::uint64_t raw_ids = 0, steps = 0;
    for (auto [price,length] : answer.scores) {
        int expected, n;
        Dist distance;
        std::string receipt;
        require(bool(std::cin >> expected >> distance >> receipt >> n) &&
                price == expected && distance == length && n > 0 && n < trip.graph.n,
                "wrong optimal price or clear length");
        auto route = read_list<int>(std::cin, n);
        auto witness = replay(trip, pricing, route);
        require(witness.checks == price && witness.length == length &&
                receipt == fingerprint(witness.ordered), "path or ordered interval mismatch");
        raw_ids += witness.segments;
        steps += route.size();
    }
    std::cout << "{\"s\":" << s << ",\"t\":" << t << ",\"cap\":"
              << (pricing.cap ? std::to_string(pricing.cap) : "null")
              << ",\"opt\":" << trip.direct << ",\"mandatory\":" << trip.mandatory
              << ",\"surcharge\":" << answer.surcharge << ",\"base\":" << answer.base
              << ",\"floor\":" << answer.floor << ",\"search_labels\":" << answer.labels
              << ",\"passes\":" << answer.passes << ",\"steps\":" << steps
              << ",\"raw_ids\":" << raw_ids << ",\"scores\":[";
    for (size_t i = 0; i < answer.scores.size(); ++i) {
        if (i) std::cout << ',';
        auto [q,w] = answer.scores[i];
        std::cout << '[' << q << ',' << w << ']';
    }
    std::cout << "]}\n";
}
}  // namespace

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int t = -1, s = -1;
    Dist range = -1;
    try {
        require(argc == 5, "usage: verify map.txt vertices.txt raw.txt target");
        Dataset data(argv[1]);
        auto lengths = validate_map(data, argv[2], argv[3]);
        t = std::stoi(argv[4]);
        Target target(data.graph, data.site.at(t), data.terminals);
        std::vector<Pricing> tables;
        for (Dist cap : CAPS) tables.emplace_back(data.graph, lengths, cap);
        for (auto [site,u] : data.site) {
            if (site == t) continue;
            s = site;
            Trip trip(target, u);
            Solution previous;
            for (const auto& table : tables) {
                range = table.cap;
                auto answer = solve(trip, table);
                if (!previous.scores.empty()) compare_ranges(previous, answer);
                check(s, t, trip, table, answer);
                previous = std::move(answer);
            }
        }
        end_of_input(std::cin);
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "source " << s << ", target " << t << ", cap " << range
                  << ", " << error.what() << '\n';
        return 1;
    }
}
