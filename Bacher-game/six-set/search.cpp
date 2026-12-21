#include "game.hpp"

int main(int argc, char** argv) {
    const int horizon = argc > 1 ? std::atoi(argv[1]) : 65536;
    const int inspect = argc > 2 ? std::atoi(argv[2]) : 896;
    std::array<int,64> top{};
    for (int mask = 1; mask < 64; ++mask) {
        State seed;
        for (int i = 0; i < 6; ++i)
            if ((mask >> i) & 1)
                seed.push_back(1 << i);
        if (!losing(seed)) return 2;
        top[mask] = row_for(seed);
    }
    std::printf("%zu core rows, %zu small game positions\n", rows.size(), small.size());
    std::array<int, 8> successes{}; // Count candidates passing all tests up to each size.
    for (int base = 64; base <= horizon; base += 64) {
        Word previous_full=rows[top[63]].value;
        for (Row& row : rows) {
            Word available = ~Word(0);
            for (int id : row.children)
                available &= ~rows[id].value;
            for (int a : row.core)
                available &= ~(row.value >> (64 - a));
            Word output = 0;
            while (available) {
                int j = __builtin_ctzll(available);
                output |= Word(1) << j;
                available &= ~(row.differences << j);
            }
            row.value = output;
        }
        if (base == inspect) {
            const State full_seed{1,2,4,8,16,32};
            for (const State& child : followers(full_seed)) {
                if (rows[ids.at(child)].value & 1) {
                    std::printf("full position has P follower with core");
                    for (int value : child) std::printf(" %d",value);
                    std::printf(" and x=%d\n",base);
                }
            }
            for (int a : full_seed)
                if ((previous_full >> (64-a)) & 1)
                    std::printf("full position has P follower with original core and x=%d\n",base-a);
        }
        int first_fail = 8;
        for (int mask = 1; mask < 64; ++mask) {
            if (!(rows[top[mask]].value & 1)) {
                int size = __builtin_popcount(unsigned(mask)) + 1;
                first_fail = std::min(first_fail,size);
                if (base == inspect)
                    std::printf("  x=%d N core mask=%d size=%d\n",base,mask,size);
            }
        }
        for (int size = 1; size < first_fail; ++size)
            ++successes[size];
        if (first_fail == 7) {
            std::printf("all proper subsets P at x=%d\n", base);
            std::fflush(stdout);
        }
        if (first_fail == 8) {
            std::printf("HEREDITARY SEVEN at x=%d\n",base);
            std::fflush(stdout);
        }
    }
    for (int size = 2; size <= 7; ++size)
        std::printf("passing through size %d : %d multiples of 64 <= %d\n",size,successes[size],horizon);
    return 0;
}
