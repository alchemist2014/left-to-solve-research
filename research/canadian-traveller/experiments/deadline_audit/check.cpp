#include "io.hpp"
#include "price.hpp"
#include <chrono>

using namespace audit;

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int t = -1, source = -1;
    const char* factor = "index";
    try {
        require(argc == 3 || (argc == 4 && std::string(argv[3]) == "--cross"),
                "usage: check map target-key [--cross] < records");
        const bool cross = argc == 4;
        using Clock = std::chrono::steady_clock;
        auto start = Clock::now();
        Dataset data(argv[1]);
        t = std::stoi(argv[2]);
        Target index(data.graph, data.site.at(t), data.terminals);
        auto built = Clock::now();
        struct Totals { std::int64_t base = 0, best = 0, length = 0, labels = 0; };
        std::array<Totals, 8> totals;
        int mandatory = 0, pairs = 0;
        Dist clear = 0;
        std::ostringstream frontier;
        for (auto [key, vertex] : data.site) {
            if (key == t) continue;
            source = key;
            factor = "row";
            Row row(std::cin, data);
            require(row.s == key && row.t == t, "unexpected source or target");
            Trip trip(index, vertex);
            require(row.opt == trip.direct, "wrong clear optimum");
            require(row.mandatory == trip.mandatory, "wrong mandatory segment count");
            mandatory += trip.mandatory;
            clear += trip.direct;
            ++pairs;
            for (size_t i = 0; i < RATIOS.size(); ++i) {
                Ratio ratio = RATIOS[i];
                factor = ratio.name;
                const auto& base = row.base[i];
                const auto& best = row.best[i];
                require(base.path == trip.base, "different base route");
                base.verify(trip.evaluate(base.path, ratio));
                best.verify(trip.evaluate(best.path, ratio));
                // The optimizer receives only a ratio. In particular it
                // receives neither the archived cost nor any candidate path.
                std::vector<Score> trace;
                auto score = trip.solve(ratio, ratio.num == 2 ? &trace : nullptr);
                if (score != Score{best.checks, best.length}) {
                    std::cerr << "expected " << best.checks << ' ' << best.length <<
                                 ", recomputed " << score.first << ' ' << score.second << '\n';
                    throw std::runtime_error("wrong optimum or length tiebreak");
                }
                if (cross) {
                    const auto verified = price_sweep(trip, ratio, ratio.num == 2);
                    require(verified.base == base.checks && verified.best == score &&
                            verified.trace == trace, "price-first comparison failed");
                }
                for (auto [price, length] : trace)
                    frontier << key << ',' << t << ',' << price << ',' << length << '\n';
                totals[i].base += base.checks;
                totals[i].best += score.first;
                totals[i].length += score.second;
                totals[i].labels += trip.expanded;
            }
        }
        end_of_input(std::cin);
        auto end = Clock::now();
        auto ms = [](auto interval) {
            return std::chrono::duration_cast<std::chrono::milliseconds>(interval).count();
        };
        std::cout << "{\"target\":" << t << ",\"pairs\":" << pairs << ",\"clear\":" << clear
                  << ",\"mandatory\":" << mandatory << ",\"scanned\":" << index.scanned
                  << ",\"settled\":" << index.settled << ",\"index_ms\":" << ms(built-start)
                  << ",\"search_ms\":" << ms(end-built) << ",\"ratios\":{";
        for (size_t i = 0; i < totals.size(); ++i) {
            const auto& a = totals[i];
            if (i) std::cout << ',';
            std::cout << '"' << RATIOS[i].name << "\":{\"base\":" << a.base
                      << ",\"best\":" << a.best << ",\"length\":" << a.length
                      << ",\"labels\":" << a.labels << '}';
        }
        std::cout << "}}\n" << frontier.str();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "source " << source << ", target " << t << ", ratio " << factor
                  << ", " << e.what() << '\n';
        return 1;
    }
}
