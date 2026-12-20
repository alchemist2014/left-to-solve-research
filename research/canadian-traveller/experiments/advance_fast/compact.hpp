#pragma once

#include "network.hpp"

#include <bitset>

namespace directed {

// Store an integer array relative to the pinned clear array for this target
// when that saves space. Each block records a bitmap of differing entries
// and the index of its first replacement value. Lookups are constant time.
class CachedIndex {
    const int *base = nullptr;
    Index data;
    std::vector<std::uint64_t> changed;
    std::vector<std::uint32_t> offset;

public:
    bool empty() const { return !base && data.empty(); }

    std::size_t bytes() const {
        return sizeof(int)*data.capacity() + sizeof(std::uint64_t)*changed.capacity()
             + sizeof(std::uint32_t)*offset.capacity();
    }

    void store(Index input, const CachedIndex *clear) {
        if (!empty()) throw std::logic_error("cache array already set");
        if (!clear || clear->data.size() != input.size() || input.size() < 128) {
            data = std::move(input);
            return;
        }
        const int *original = clear->data.data();
        std::size_t blocks = (input.size()+63)/64;
        std::vector<std::uint64_t> masks(blocks);
        std::vector<std::uint32_t> starts(blocks);
        std::uint32_t count = 0;
        for (std::size_t b = 0; b < blocks; ++b) {
            auto begin = b*64, end = std::min(begin+64, input.size());
            if (std::equal(input.data()+begin, input.data()+end, original+begin)) continue;
            starts[b] = count;
            for (auto i = begin; i < end; ++i) {
                if (input[i] != original[i]) {
                    masks[b] |= UINT64_C(1) << (i-begin);
                    ++count;
                }
            }
        }
        if (3*blocks + count >= input.size()) {
            data = std::move(input);
            return;
        }
        base = original;
        if (!count) return;
        data.reserve(count);
        for (std::size_t b = 0; b < blocks; ++b) {
            auto mask = masks[b];
            for (auto i = b*64; mask; ++i, mask >>= 1) {
                if (mask & 1) data.push_back(input[i]);
            }
        }
        changed = std::move(masks);
        offset = std::move(starts);
    }

    int operator[](int i) const {
        if (!base) return data[i];
        if (changed.empty()) return base[i];
        auto mask = changed[i/64];
        auto bit = UINT64_C(1) << (i%64);
        if (!(mask & bit)) return base[i];
        auto prior = std::bitset<64>(mask & (bit-1)).count();
        return data[offset[i/64] + prior];
    }
};

struct CachedMandatory {
    CachedIndex first, following;
};

}  // namespace directed
