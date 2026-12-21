#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using State = std::array<int, 5>;

// Store one bit per state in the rectangular box. Unset bits represent
// losing positions, including positions with no legal move.
class WinningPositions {
public:
    explicit WinningPositions(const State& bounds) {
        std::uint64_t cells = 1;
        for (std::size_t i = 0; i < bounds.size(); ++i) {
            strides_[i] = cells;
            cells *= bounds[i] + 1;
        }
        if (cells > 250'000'000) throw std::runtime_error("box too large");
        bits_.resize((cells + 63) / 64);
    }

    bool contains(const State& state) const {
        const auto index = index_of(state);
        return (bits_[index / 64] & (std::uint64_t{1} << (index % 64))) != 0;
    }

    void mark(const State& state) {
        const auto index = index_of(state);
        bits_[index / 64] |= std::uint64_t{1} << (index % 64);
    }

private:
    std::uint64_t index_of(const State& state) const {
        std::uint64_t index = 0;
        for (std::size_t i = 0; i < state.size(); ++i) {
            index += state[i] * strides_[i];
        }
        return index;
    }

    std::array<std::uint64_t, 5> strides_{};
    std::vector<std::uint64_t> bits_;
};

bool has_winning_move(const State& state, const WinningPositions& winners) {
    for (std::size_t i = 0; i < state.size(); ++i) {
        // Zero pads a deleted entry. Repeated choices of the same value
        // would produce the same sorted child.
        if (state[i] == 0 || (i > 0 && state[i] == state[i - 1])) continue;

        for (std::size_t j = i + 1; j < state.size(); ++j) {
            if (j > i + 1 && state[j] == state[j - 1]) continue;

            State child = state;
            child[j] -= state[i];

            // Only the reduced entry can be out of order. If it becomes
            // zero, reinserting it also moves it into the leading padding.
            std::size_t position = j;
            while (position > 0 && child[position] < child[position - 1]) {
                std::swap(child[position], child[position - 1]);
                --position;
            }
            if (!winners.contains(child)) return true;
        }
    }
    return false;
}

bool wins(State bounds) {
    std::sort(bounds.begin(), bounds.end());
    int common_divisor = 0;
    for (int value : bounds) common_divisor = std::gcd(common_divisor, value);
    for (int& value : bounds) value /= common_divisor;

    // A subtraction followed by sorting only decreases coordinates. Thus
    // each child remains in the starting box and precedes its parent when
    // we visit sorted tuples in (e,d,c,b,a) order.
    WinningPositions winners(bounds);
    for (int e = 1; e <= bounds[4]; ++e) {
        for (int d = 0; d <= std::min(e, bounds[3]); ++d) {
            for (int c = 0; c <= std::min(d, bounds[2]); ++c) {
                for (int b = 0; b <= std::min(c, bounds[1]); ++b) {
                    for (int a = 0; a <= std::min(b, bounds[0]); ++a) {
                        const State state{a, b, c, d, e};
                        if (has_winning_move(state, winners)) winners.mark(state);
                    }
                }
            }
        }
    }
    return winners.contains(bounds);
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2 || argc > 6) return 2;
    State state{};
    const std::size_t count = argc - 1;
    for (std::size_t i = 0; i < count; ++i) {
        state[state.size() - count + i] = std::stoi(argv[i + 1]);
    }
    std::cout << (wins(state) ? "N" : "P") << '\n';
}
