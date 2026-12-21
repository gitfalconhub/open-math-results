#include "box.hpp"

#include <iostream>
#include <map>
#include <set>
#include <string>

namespace {

using Core = std::vector<int>;
using Word = std::uint64_t;
constexpr int width = 64;
constexpr int history = 7;  // Up to five full words and one partial word of look-back.
using Window = std::array<Word, history>;

std::set<Core> followers(const Core& core) {
    std::set<Core> unique;
    for (std::size_t i = 0; i < core.size(); ++i) {
        for (std::size_t j = i + 1; j < core.size(); ++j) {
            Core child = core;
            if (child[i] == child[j]) child.erase(child.begin() + j);
            else child[j] -= child[i];
            std::sort(child.begin(), child.end());
            unique.insert(child);
        }
    }
    return unique;
}

using BaseBox = LabeledBox<7>;

BaseBox::Position padded(Core state) {
    std::sort(state.begin(), state.end());
    BaseBox::Position result{};
    std::copy(state.begin(), state.end(), result.end() - state.size());
    return result;
}

struct Row {
    Core steps;
    std::vector<int> children;
    Window words{};
    Word within_word = 1;  // The selected offset itself must also leave the pending set.

    bool get(int x) const {
        return (words[(x / width) % history] >> (x % width)) & 1;
    }
};

class RowTable {
public:
    explicit RowTable(const Core& seed)
        : max_pile_(seed.back()), first_((max_pile_ / width + 1) * width),
          base_(bounds(seed)) {}

    bool core_loses(const Core& core) const { return !base_.wins(padded(core)); }
    int first_block() const { return first_ / width; }
    Word word(int id, int block) const { return rows_[id].words[block % history]; }

    int add(const Core& core) {
        auto found = indices_.find(core);
        if (found != indices_.end()) return found->second;

        Row row;
        for (const Core& child : followers(core)) row.children.push_back(add(child));
        row.steps = core;
        row.steps.erase(std::unique(row.steps.begin(), row.steps.end()), row.steps.end());
        for (int step : row.steps) {
            if (step < width) row.within_word |= Word{1} << step;
        }

        // Direct play supplies the boundary where x can be the smaller pile.
        // For x larger than every core entry, use the same recurrence as below.
        for (int x = 0; x < first_; ++x) {
            bool loses = true;
            if (x <= max_pile_) {
                Core initial = core;
                if (x > 0) initial.push_back(x);
                loses = core_loses(initial);
            } else {
                for (int child : row.children) {
                    if (rows_[child].get(x)) loses = false;
                }
                for (int step : row.steps) {
                    if (row.get(x - step)) loses = false;
                }
            }
            if (loses) row.words[x / width] |= Word{1} << (x % width);
        }

        int id = static_cast<int>(rows_.size());
        rows_.push_back(std::move(row));
        indices_[core] = id;
        return id;
    }

    void advance(int block) {
        const int slot = block % history;
        for (Row& row : rows_) {
            Word allowed = ~Word{0};
            for (int child : row.children) allowed &= ~word(child, block);

            // Shift previous words into the current block for each x-step.
            // Within-block predecessors are processed below in increasing order.
            for (int step : row.steps) {
                int whole = step / width;
                int offset = step % width;
                if (whole > 0) allowed &= ~(row.words[(block - whole) % history] << offset);
                if (offset > 0) {
                    allowed &= ~(row.words[(block - whole - 1) % history] >> (width - offset));
                }
            }
            Word result = 0;
            Word pending = allowed;
            while (pending) {
                int first = __builtin_ctzll(pending);
                result |= Word{1} << first;
                pending &= ~(row.within_word << first);
            }

            // Independently check the defining equation for all 64 bits at once.
            Word rhs = allowed;
            for (int step : row.steps) {
                if (step < width) rhs &= ~(result << step);
            }
            if (rhs != result) throw std::logic_error("inconsistent game recurrence");
            row.words[slot] = result;
        }
    }

private:
    static BaseBox::Position bounds(Core seed) {
        seed.push_back(seed.back());
        return padded(seed);
    }

    int max_pile_, first_;
    BaseBox base_;
    std::map<Core, int> indices_;
    std::vector<Row> rows_;
};

}  // namespace

int main(int argc, char** argv) {
    if (argc < 4 || argc > 9) return 2;
    int limit = std::stoi(argv[1]);
    int max_core = std::stoi(argv[2]);
    Core seed;
    for (int i = 3; i < argc; ++i) seed.push_back(std::stoi(argv[i]));
    if (limit < 1 || max_core < 1 || max_core > static_cast<int>(seed.size()) ||
        seed.front() < 1 || seed.back() > 320 || !std::is_sorted(seed.begin(), seed.end()) ||
        std::adjacent_find(seed.begin(), seed.end()) != seed.end()) return 2;

    RowTable table(seed);
    std::array<std::vector<int>, 7> roots;
    for (unsigned mask = 1; mask < (1u << seed.size()); ++mask) {
        Core core;
        for (std::size_t i = 0; i < seed.size(); ++i) {
            if ((mask >> i) & 1) core.push_back(seed[i]);
        }
        if (!table.core_loses(core)) throw std::logic_error("seed contains a winning subset");
        if (static_cast<int>(core.size()) <= max_core) roots[core.size()].push_back(table.add(core));
    }

    std::array<int, 8> counts{};
    for (int start = 0; start <= limit; start += width) {
        int block = start / width;
        if (block >= table.first_block()) table.advance(block);
        Word candidates = ~Word{0};
        for (int bit = 0; bit < width; ++bit) {
            int x = start + bit;
            if (x < 1 || x > limit || std::binary_search(seed.begin(), seed.end(), x)) {
                candidates &= ~(Word{1} << bit);
            }
        }
        for (int k = 1; k <= max_core; ++k) {
            for (int id : roots[k]) candidates &= table.word(id, block);
            counts[k + 1] += __builtin_popcountll(candidates);
        }
        while (candidates) {
            int first = __builtin_ctzll(candidates);
            std::cout << start + first << '\n';
            candidates &= candidates - 1;
        }
    }
    for (int k = 2; k <= max_core + 1; ++k) std::cerr << k << ' ' << counts[k] << '\n';
}
