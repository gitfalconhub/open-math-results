#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {

constexpr std::size_t target_size = 7;

std::size_t triangular(int n) {
    return static_cast<std::size_t>(n) * (n + 1) / 2;
}

std::size_t tetrahedral(int n) {
    return static_cast<std::size_t>(n) * (n + 1) * (n + 2) / 6;
}

class GameOutcomes {
public:
    explicit GameOutcomes(int limit)
        : pair_stride_(limit + 1),
          pairs_(pair_stride_ * pair_stride_),
          triples_(tetrahedral(limit)) {
        // A pair has one possible child. Equal entries leave a losing singleton.
        for (int b = 1; b <= limit; ++b) {
            for (int a = 1; a <= b; ++a) {
                pairs_[pair_index(a, b)] = (a == b || !pair_wins(a, b - a));
            }
        }

        // In (c,b,a) order, every triple child is already known. Subtracting
        // equal entries deletes one of them and leaves a pair.
        for (int c = 1; c <= limit; ++c) {
            for (int b = 1; b <= c; ++b) {
                for (int a = 1; a <= b; ++a) {
                    const bool win_ab = a == b ? !pair_wins(a, c)
                                               : !triple_wins(a, b - a, c);
                    const bool win_ac = a == c ? !pair_wins(a, b)
                                               : !triple_wins(a, b, c - a);
                    const bool win_bc = b == c ? !pair_wins(a, b)
                                               : !triple_wins(a, b, c - b);
                    triples_[triple_index(a, b, c)] = win_ab || win_ac || win_bc;
                }
            }
        }
    }

    bool pair_wins(int a, int b) const {
        if (a > b) std::swap(a, b);
        return pairs_[pair_index(a, b)] != 0;
    }

    bool triple_wins(int a, int b, int c) const {
        if (a > b) std::swap(a, b);
        if (b > c) std::swap(b, c);
        if (a > b) std::swap(a, b);
        return triples_[triple_index(a, b, c)] != 0;
    }

private:
    // Both index functions take positive entries in nondecreasing order.
    std::size_t pair_index(int a, int b) const {
        return b * pair_stride_ + a;
    }

    static std::size_t triple_index(int a, int b, int c) {
        // Skip all smaller maxima c, then all smaller middle entries b.
        return tetrahedral(c - 1) + triangular(b - 1) + (a - 1);
    }

    std::size_t pair_stride_;
    std::vector<std::uint8_t> pairs_;
    std::vector<std::uint8_t> triples_;
};

using Counts = std::array<std::uint64_t, target_size + 1>;

// Each candidate can already extend the current seed. After choosing one,
// later candidates need only pass pairs and triples containing that choice.
void enumerate(const GameOutcomes& outcomes, std::vector<int>& seed,
               const std::vector<int>& candidates, Counts& counts) {
    for (std::size_t i = 0; i < candidates.size(); ++i) {
        const int chosen = candidates[i];
        seed.push_back(chosen);
        ++counts[seed.size()];

        if (seed.size() == target_size) {
            for (int value : seed) std::cout << value << ' ';
            std::cout << '\n';
        } else {
            std::vector<int> next;
            for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                const int value = candidates[j];
                if (outcomes.pair_wins(chosen, value)) continue;

                // chosen is the last element. Only earlier seed elements
                // yield a three-element subset together with chosen and value.
                const bool winning_triple = std::any_of(
                    seed.begin(), seed.end() - 1, [&](int earlier) {
                        return outcomes.triple_wins(earlier, chosen, value);
                    });
                if (!winning_triple) next.push_back(value);
            }
            enumerate(outcomes, seed, next, counts);
        }
        seed.pop_back();
    }
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int limit = std::stoi(argv[1]);
    if (limit < 1 || limit > 600) return 2;

    const GameOutcomes outcomes(limit);
    std::vector<int> candidates(limit);
    std::iota(candidates.begin(), candidates.end(), 1);
    std::vector<int> seed;
    Counts counts{};
    enumerate(outcomes, seed, candidates, counts);

    for (std::size_t size = 1; size <= target_size; ++size) {
        std::cerr << size << ' ' << counts[size] << '\n';
    }
}
