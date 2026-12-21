#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using State = std::vector<int>;
using Word = uint64_t;

std::vector<State> followers(const State& state) {
    std::set<State> distinct;
    for (size_t i = 0; i < state.size(); ++i) {
        for (size_t j = 0; j < i; ++j) {
            State child = state;
            if (child[i] == child[j])
                child.erase(child.begin() + i);
            else
                child[i] -= child[j];
            std::sort(child.begin(), child.end());
            distinct.insert(child);
        }
    }
    return {distinct.begin(), distinct.end()};
}

std::unordered_map<Word, bool> small;
bool losing(const State& state) {
    Word key = 0;
    for (int value : state)
        key = 64 * key + value; // Base 64 is injective here: every value is in [1,32].
    auto it = small.find(key);
    if (it != small.end())
        return it->second;
    for (const State& child : followers(state))
        if (losing(child))
            return small[key] = false;
    return small[key] = true;
}

struct Row {
    State core;
    std::vector<int> children;
    Word differences = 1;
    Word value = 0;
};

std::vector<Row> rows;
std::map<State, int> ids;
int row_for(const State& core) {
    auto it = ids.find(core);
    if (it != ids.end())
        return it->second;
    Row row;
    row.core = core;
    row.core.erase(std::unique(row.core.begin(), row.core.end()), row.core.end());
    for (int a : row.core)
        row.differences |= Word(1) << a;
    for (const State& child : followers(core))
        row.children.push_back(row_for(child));
    for (int x = 1; x <= 32; ++x) {
        State state = core;
        state.push_back(x);
        std::sort(state.begin(), state.end());
        row.value |= Word(losing(state)) << x;
    }
    for (int x = 33; x < 64; ++x) {
        bool p = true;
        for (int id : row.children)
            if ((rows[id].value >> x) & 1)
                p = false;
        for (int a : row.core)
            if ((row.value >> (x - a)) & 1)
                p = false;
        row.value |= Word(p) << x;
    }
    int id = int(rows.size());
    rows.push_back(std::move(row));
    return ids[core] = id;
}

