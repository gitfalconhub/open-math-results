#pragma once

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

// Give each entry a permanent label. A zero records a removed entry. Subtracting
// from a positive coordinate decreases the mixed-radix index and stays in bounds.
template<std::size_t N>
class LabeledBox {
public:
    using Position = std::array<int, N>;

    explicit LabeledBox(const Position& bounds) : bounds_(bounds) {
        std::uint64_t cells = 1;
        for (std::size_t i = 0; i < N; ++i) {
            if (bounds[i] < 0) throw std::invalid_argument("negative pile bound");
            stride_[i] = cells;
            cells *= static_cast<std::uint64_t>(bounds[i]) + 1;
            if (cells > 500'000'000) throw std::length_error("box exceeds replay budget");
        }
        winning_.resize((cells + 63) / 64);
        Position state{};
        fill<N>(state, 0);
    }

    bool wins(const Position& state) const {
        std::uint64_t index = 0;
        for (std::size_t i = 0; i < N; ++i) {
            if (state[i] < 0 || state[i] > bounds_[i]) {
                throw std::out_of_range("query outside box");
            }
            index += static_cast<std::uint64_t>(state[i]) * stride_[i];
        }
        return bit(index);
    }

private:
    bool bit(std::uint64_t index) const {
        return (winning_[index / 64] >> (index % 64)) & 1;
    }

    bool has_losing_child(const Position& state, std::uint64_t index) const {
        for (std::size_t i = 0; i < N; ++i) {
            if (state[i] == 0) continue;
            for (std::size_t j = i + 1; j < N; ++j) {
                if (state[j] == 0) continue;
                // When the piles are equal either deletion gives the same
                // unlabeled game. Follow the option which subtracts from j.
                std::uint64_t change = state[i] <= state[j]
                    ? state[i] * stride_[j] : state[j] * stride_[i];
                if (!bit(index - change)) return true;
            }
        }
        return false;
    }

    template<std::size_t K>
    void fill(Position& state, std::uint64_t index) {
        if constexpr (K == 0) {
            if (has_losing_child(state, index)) {
                winning_[index / 64] |= std::uint64_t{1} << (index % 64);
            }
        } else {
            constexpr std::size_t i = K - 1;
            for (int value = 0; value <= bounds_[i]; ++value) {
                state[i] = value;
                fill<i>(state, index + value * stride_[i]);
            }
        }
    }

    Position bounds_;
    std::array<std::uint64_t, N> stride_{};
    std::vector<std::uint64_t> winning_;
};
