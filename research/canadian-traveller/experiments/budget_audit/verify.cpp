// Re-evaluate every ordered check list using the second replacement index.
// This executable has no access to the optimizer's internal price labels.
#include "../deadline_audit/io.hpp"

using namespace audit;

int main(int argc, char** argv) {
    try {
        std::ios_base::sync_with_stdio(false);
        std::cin.tie(nullptr);
        require(argc == 3, "usage: verify road.txt target");
        Dataset data(argv[1]);
        int target = std::stoi(argv[2]);
        Target index(data.graph, data.site.at(target), data.terminals);
        constexpr Ratio ratio{"two", 2, 1};
        int trips = 0, plans = 0;
        Dist paid = 0;
        for (auto [key, v] : data.site) {
            if (key == target) continue;
            Trip trip(index, v);
            int s, t, compulsory, count;
            Dist direct;
            require(bool(std::cin >> s >> t >> direct >> compulsory >> count) &&
                    s == key && t == target && count > 0 && count <= 21 &&
                    trip.direct == direct && trip.mandatory == compulsory,
                    "invalid budget trip");
            int first = -1, previous = -1;
            Dist length = INF;
            ++trips;
            for (int i = 0; i < count; ++i) {
                Witness w;
                int n;
                require(bool(std::cin >> w.checks >> w.length >> w.sha >> n)
                        && n > 0 && n < data.graph.n && w.checks > previous
                        && w.checks <= data.raw_m && w.length < length,
                        "invalid choice");
                if (!i) first = w.checks;
                require(w.checks <= first + 20, "outside recorded range");
                w.path = read_list<int>(std::cin, n);
                w.verify(trip.evaluate(w.path, ratio));
                previous = w.checks;
                length = w.length;
                paid += w.checks;
                ++plans;
            }
        }
        end_of_input(std::cin);
        std::cout << trips << ' ' << plans << ' ' << paid << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
