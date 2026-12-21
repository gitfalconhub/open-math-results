// Check one six-pile position and each legal move in a sorted 128-bit row table.
#include "base.hpp"

struct Target {
    Core core;
    int x;
    int row;
    bool loses = false;
};

int main() {
    const Core seed = {1, 2, 4, 8, 32, 80};
    const Core core = {1, 2, 4, 8, 32};
    const int x = 2239232;
    SmallTable boundary(seed);
    Rows table{boundary, seed.back(), {}, {}};
    std::vector<Target> targets;
    auto add = [&](const Core& piles, int last) {
        targets.push_back({piles, last, table.add(piles)});
    };
    add(core, x);
    for (const Core& follower : children(core)) add(follower, x);
    for (int step : core) add(core, x - step);

    for (int block = 0; block <= x / 128; ++block) {
        if (block > 0) table.advance();
        for (Target& target : targets) {
            if (target.x / 128 == block) {
                target.loses = (table.rows[target.row].last >> (target.x % 128)) & 1;
            }
        }
    }
    std::cout << "Original outcome " << (targets.front().loses ? "P" : "N") << '\n';
    for (std::size_t i = 1; i < targets.size(); ++i) {
        if (targets[i].loses) {
            std::cout << "P option:";
            for (int step : targets[i].core) std::cout << ' ' << step;
            std::cout << ' ' << targets[i].x << '\n';
        }
    }
}
