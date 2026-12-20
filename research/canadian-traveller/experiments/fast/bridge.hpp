#pragma once

#include "support.hpp"

namespace bridge {

// One journey. The only link to the simulator is an endpoint attempt.
class Traveller {
    const Graph &g;
    TreeCache &cache;
    Support &support;
    std::function<bool(int)> attempt;
    int s, t, pos, k;
    SplitMix64 rng;
    Mask known;
    std::vector<int> observed;
    Path steps;
    std::size_t anchor = 0;

    const Labels &labels(int root, Length cutoff, int stop = -1) {
        return cache.get(root, observed, known, cutoff, stop);
    }

    bool complete() const { return int(observed.size()) == k; }

    int advance(const Path &path, bool track_gates = false) {
        for (int e : path) {
            if (known[e]) throw std::logic_error("repeated recorded failure");
            int next = g.other(e, pos);
            if (!attempt(e)) {
                if (complete()) throw std::invalid_argument("advertised budget exceeded");
                known[e] = 1;
                observed.insert(std::lower_bound(observed.begin(), observed.end(), e), e);
                return e;
            }
            steps.push_back(e);
            pos = next;
            if (pos == t) break;
            if (track_gates && support.bridge(e)) {
                if (pos != support.gate(e)) throw std::logic_error("upstream crossing");
                anchor = steps.size();
            }
        }
        return -1;
    }

    void rewind(std::size_t depth) {
        if (depth > steps.size()) throw std::logic_error("invalid rewind depth");
        while (steps.size() > depth) {
            int e = steps.back();
            steps.pop_back();
            if (!attempt(e)) throw std::logic_error("open edge changed");
            pos = g.other(e, pos);
        }
    }

    // Keep the support frozen across the prefix, detours and local trials.
    void trip(int x, const Path &first, const Path &suffix, Length q) {
        int e = advance(first);
        if (pos == t) return;
        if (e >= 0) {
            if (support.prefix_trial(e, x)) advance(support.detour(pos, e));
            return;
        }
        anchor = steps.size();
        e = advance(suffix, true);
        if (pos == t) return;
        if (e < 0) throw std::logic_error("suffix missed the target");
        if (support.bridge(e)) return;
        advance(support.detour(pos, e), true);
        while (pos != t) {
            rewind(anchor);
            const Labels &tail = labels(t, q, pos);
            if (tail.dist[pos] > q) return;
            advance(tail.up(g, pos), true);
        }
    }

    bool finish(Length limit) {
        const Labels &tree = labels(t, limit, s);
        if (tree.dist[s] == infinity || tree.dist[s] > limit) return false;
        advance(tree.up(g, s));
        if (pos != t) throw std::logic_error("open route missed the target");
        return true;
    }

    bool phase(Cap cap) {
        Reservations stack;
        while (true) {
            if (complete()) return finish(cap.limit);
            const Labels &tail = labels(t, cap.q);
            const Labels &head = labels(s, cap.before);
            if (!support.build(head, tail, known, cap)) return false;
            int x = support.choose(stack, rng);
            auto [first, suffix] = support.plan(x, head, tail);
            trip(x, first, suffix, cap.q);
            if (pos == t) return true;
            rewind(0);
        }
    }

public:
    Traveller(const Graph &graph, TreeCache &trees, Support &work,
              int source, int target, int budget, std::uint64_t seed,
              std::function<bool(int)> observe)
        : g(graph), cache(trees), support(work), attempt(std::move(observe)),
          s(source), t(target), pos(s), k(std::min(budget, int(g.edges.size()))),
          rng(seed), known(g.edges.size()) {}

    void navigate() {
        if (s == t) return;
        Schedule schedule;
        bool first = true;
        while (true) {
            if (complete()) {
                if (!finish(infinity)) throw std::invalid_argument("no surviving route");
                return;
            }
            Length distance = labels(t, infinity, s).dist[s];
            if (distance == infinity) throw std::invalid_argument("no surviving route");
            if (first) {
                schedule.start(g, k, distance, rng);
                first = false;
            }
            if (phase(schedule.at_least(distance))) return;
            schedule.advance();
        }
    }
};

}  // namespace bridge
