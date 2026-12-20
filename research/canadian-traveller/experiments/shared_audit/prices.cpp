// Independent integer pricing oracle. A reverse label holds spare money and
// maximum departure slack over the source's clear distance to this vertex.
#include "index.hpp"
#include <iostream>
#include <queue>
#include <tuple>

namespace replay {
using Label = std::tuple<Cm, Cm, int>;
constexpr Cm MAX_PRICE = std::numeric_limits<Cm>::max();

struct Tier {
    int threshold;
    Cm charge, last;
};

class Pricer {
    const Index &g;
    std::vector<std::vector<Tier>> toll;
    std::vector<Cm> change, best;
    std::vector<int> touched, priced;
    std::priority_queue<Label> heap;
    Cm labels = 0, claims = 0, entries = 0;

    // A price at threshold r can be avoided iff the departure at this tail
    // is early enough for the position r places back from the far end.
    Cm avoid(const Target &goal, Cm direct, const Arc &arc, int r) const {
        if (change[arc.road] == -1) return 2*direct;
        Cm offset = arc.backtrack[arc.backtrack.size()-r];
        if (offset < 0 || goal.clear[arc.tail] < 0) return -1;
        Cm local = goal.clear[arc.tail];
        if (goal.first[arc.tail] == arc.road) {
            if (goal.extra[arc.tail] < 0) return -1;
            local += goal.extra[arc.tail];
        }
        return 2*(direct+change[arc.road]-offset)-local;
    }

    void prices(std::istream &in, int i, int j) {
        for (int a : priced) toll[a].clear();
        priced.clear();
        const auto &target = g.target[j];
        for (auto [e, delta] : target.changes[i]) change[e] = delta;
        int n = integer(in, 0, 2*g.physical, "excessive claim length");
        entries += n;
        for (int k = 0; k < n; ++k) {
            int a = integer(in, 0, int(g.arcs.size())-1, "bad priced arc");
            const auto &arc = g.arcs[a];
            int q = integer(in, 1, int(arc.backtrack.size()), "bad price threshold");
            Cm value = number(in, 1, MAX_PRICE, "bad integer price");
            if (toll[a].empty()) priced.push_back(a);
            Cm last = avoid(target, target.clear[g.vertex[i]], arc, q);
            toll[a].push_back({q, value, last});
        }
        for (int a : priced) {
            auto &tiers = toll[a];
            std::sort(tiers.begin(), tiers.end(), [](const Tier &l, const Tier &r) {
                return l.threshold < r.threshold;
            });
            for (size_t k = 1; k < tiers.size(); ++k)
                check(tiers[k-1].threshold < tiers[k].threshold, "duplicate tier");
        }
        for (auto item : target.changes[i]) change[item.first] = 0;
    }

    // Try each possible prefix of the positive charges. Paying more permits
    // later departures, bounded both by the next unpaid tier and by the suffix.
    void prepend(int a, Cm prefix, Cm departure, Cm money) {
        int u = g.arcs[a].tail;
        if (departure-prefix <= best[u]) return;
        Cm kept = -1;
        for (const auto &tier : toll[a]) {
            if (tier.last >= departure) break;
            Cm slack = tier.last-prefix;
            if (slack > kept && slack > best[u]) {
                heap.emplace(money, slack, u);
                kept = slack;
            }
            if (money < tier.charge) return;
            money -= tier.charge;
        }
        heap.emplace(money, departure-prefix, u);
    }

    // Lexicographically maximize remaining budget, then remaining slack.
    // Both coordinates decrease weakly along a reverse transition. Once a
    // label is popped, the only useful later arrivals have strictly more
    // slack than every earlier label at that junction.
    void verify(int i, int j, Cm claim) {
        for (int x : touched) best[x] = -1;
        touched.clear();
        heap = {};
        int s = g.vertex[i], t = g.vertex[j];
        const auto &prefix = g.source[i];
        heap.emplace(claim, prefix[t], t);
        while (!heap.empty()) {
            auto [money, slack, v] = heap.top();
            heap.pop();
            if (slack <= best[v]) continue;
            if (best[v] < 0) touched.push_back(v);
            best[v] = slack;
            ++labels;
            if (v == s) {
                if (money > 0)
                    throw std::runtime_error("overstated minimum, actual " +
                                             std::to_string(claim-money));
                return;
            }
            for (int a : g.incoming[v]) {
                const Arc &arc = g.arcs[a];
                if (prefix[arc.tail] < 0) continue;
                Cm latest = slack + prefix[v] - g.chains[arc.road].length;
                prepend(a, prefix[arc.tail], latest, money);
            }
        }
        throw std::runtime_error("no route reaches the stated price");
    }

public:
    explicit Pricer(const Index &index)
        : g(index), toll(g.arcs.size()), change(g.m), best(g.n, -1) {}

    void run(std::istream &in) {
        std::string command;
        while (in >> command) {
            check(command == "W", "invalid pricing request");
            int i = g.site(in);
            int j = g.site(in);
            check(i != j, "trivial trip");
            Cm claim = number(in, 0, MAX_PRICE, "negative minimum");
            try {
                prices(in, i, j);
                verify(i, j, claim);
            } catch (const std::exception &err) {
                throw std::runtime_error("claim " + std::to_string(claims+1) + " (" +
                    std::to_string(g.keys[i]) + "," + std::to_string(g.keys[j]) + ") " + err.what());
            }
            ++claims;
        }
        check(in.eof(), "truncated claims");
        std::cout << "{\"claims\":" << claims << ",\"entries\":" << entries
                  << ",\"labels\":" << labels << "}\n";
    }
};
} // namespace replay

int main(int argc, char **argv) try {
    replay::check(argc == 2, "expected index path");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::ifstream file(argv[1]);
    replay::check(file.good(), "cannot open index");
    replay::Index graph(file);
    replay::Pricer(graph).run(std::cin);
} catch (const std::exception &err) {
    std::cerr << err.what() << '\n';
    return 2;
}
