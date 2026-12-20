#pragma once

#include "graph.hpp"
#include <boost/multiprecision/cpp_int.hpp>

namespace bridge {

class SplitMix64 {
    std::uint64_t state;

public:
    explicit SplitMix64(std::uint64_t seed) : state(seed) {}

    std::uint64_t getrandbits(unsigned bits) {
        if (bits > 64) throw std::invalid_argument("draw exceeds 64 bits");
        if (!bits) return 0;
        auto z = (state += UINT64_C(0x9E3779B97F4A7C15));
        z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
        return (z ^ (z >> 31)) >> (64 - bits);
    }

    std::size_t choose(std::size_t count) {
        if (!count) throw std::logic_error("empty option set");
        if (count == 1) return 0;
        unsigned bits = 0;
        for (auto v = count - 1; v; v >>= 1) ++bits;
        return getrandbits(bits) % count;
    }
};

struct Cap {
    Length q, before, limit;
};

// Exact ratio 4/3. Keep the fraction unreduced and skip empty phases
// by advancing the numerator and denominator until the bound is met.
class Schedule {
    using Big = boost::multiprecision::cpp_int;
    Big num = 0, den = 1;

public:
    void start(const Graph &g, int k, Length distance, SplitMix64 &rng) {
        Big cells = Big(128) * std::max(k, 1) * (2ULL * g.edges.size() + g.n);
        unsigned bits = 1 + unsigned(boost::multiprecision::msb(cells - 1));
        auto j = rng.getrandbits(bits);
        den = Big(1) << (2 * bits);
        Big w = den;
        for (unsigned i = 0; i < bits; ++i, j >>= 1) {
            Big square = den * w;
            if (j & 1) square = (4 * square - 1) / 3;
            else --square;
            w = boost::multiprecision::sqrt(square) + 1;
        }
        num = w * distance;
    }

    void advance() {
        num *= 4;
        den *= 3;
    }

    Cap at_least(Length distance) {
        Big limit = num / den;
        while (limit < distance) {
            advance();
            limit = num / den;
        }
        if (limit >= infinity) throw std::overflow_error("cap is too large");
        // Round each threshold separately, including 3L/4.
        return {Length(limit) / 4, Length((3 * num) / (4 * den)), Length(limit)};
    }
};

}  // namespace bridge
