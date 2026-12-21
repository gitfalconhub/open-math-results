#pragma once
// Exhaustive single-pile extensions of an arbitrary fixed six-element seed with max < 128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using Core = std::vector<int>;
using State = std::array<int,7>;
using Word = __uint128_t;

std::set<Core> children(const Core& core) {
    std::set<Core> out;
    for (int i=0; i<int(core.size()); ++i) for (int j=i+1; j<int(core.size()); ++j) {
        Core next=core;
        if (next[i]==next[j]) next.erase(next.begin()+j);
        else next[j]-=next[i];
        std::sort(next.begin(),next.end());
        out.insert(next);
    }
    return out;
}

struct SmallTable {
    State bound{}, strides{};
    std::vector<std::uint64_t> bits;

    explicit SmallTable(const Core& seed) {
        std::copy(seed.begin(),seed.end(),bound.begin());
        bound.back()=seed.back();
        std::uint64_t volume=1;
        for(int i=0;i<7;++i) {
            strides[i]=volume;
            volume*=bound[i]+1;
        }
        if(volume>500000000) throw std::runtime_error("base box exceeds budget");
        bits.resize((volume+63)/64);
        State s{};
        auto fill=[&](auto& self,int i,int ceiling)->void {
            if(i<0) {
                for(int a=0;a<7;++a) {
                    if(!s[a] || (a>0 && s[a]==s[a-1])) continue;
                    for(int b=a+1;b<7;++b) {
                        if(b>a+1 && s[b]==s[b-1]) continue;
                        State child=s;
                        child[b]-=s[a];
                        int k=b;
                        while(k && child[k]<child[k-1]) {std::swap(child[k],child[k-1]);--k;}
                        if(!wins(child)) {
                            auto id=index(s);
                            bits[id/64]|=std::uint64_t(1)<<(id%64);
                            return;
                        }
                    }
                }
                return;
            }
            for(s[i]=0;s[i]<=std::min(bound[i],ceiling);++s[i])self(self,i-1,s[i]);
        };
        fill(fill,6,bound.back());
    }
    std::uint64_t index(const State& s) const {
        std::uint64_t result=0;
        for(int i=0;i<7;++i)result+=std::uint64_t(s[i])*strides[i];
        return result;
    }
    bool wins(const State& s) const {
        auto id=index(s);
        return (bits[id/64]>>(id%64))&1;
    }
    bool loses(Core s) const {
        std::sort(s.begin(),s.end());
        State padded{};
        std::copy(s.begin(),s.end(),padded.end()-s.size());
        return !wins(padded);
    }
};

int first_one(Word w) {
    auto low=static_cast<std::uint64_t>(w);
    return low ? __builtin_ctzll(low) : 64+__builtin_ctzll(static_cast<std::uint64_t>(w>>64));
}
int bit_count(Word w) {
    return __builtin_popcountll(static_cast<std::uint64_t>(w))+__builtin_popcountll(static_cast<std::uint64_t>(w>>64));
}
struct Row {
    Core steps;
    std::vector<int> children;
    Word deleted=1, last=0;
};
struct Rows {
    const SmallTable& table;
    int seed_max;
    std::map<Core,int> index;
    std::vector<Row> rows;
    int add(const Core& core) {
        auto found=index.find(core);
        if(found!=index.end())return found->second;
        Row row;
        row.steps=core;
        row.steps.erase(std::unique(row.steps.begin(),row.steps.end()),row.steps.end());
        for(int step:row.steps)row.deleted|=Word(1)<<step;
        for(auto& child:children(core))row.children.push_back(add(child));
        for(int x=1;x<=seed_max;++x) {
            Core base=core;base.push_back(x);
            row.last|=Word(table.loses(base))<<x;
        }
        for(int x=seed_max+1;x<128;++x) {
            bool losing=true;
            for(int d:row.children)if((rows[d].last>>x)&1) {losing=false;break;}
            if(losing) for(int step:row.steps)if((row.last>>(x-step))&1) {losing=false;break;}
            row.last|=Word(losing)<<x;
        }
        int id=rows.size();rows.push_back(std::move(row));return index[core]=id;
    }
    void advance() {
        for(auto& row:rows) {
            Word eligible=~Word(0);
            for(int d:row.children)eligible&=~rows[d].last;
            for(int step:row.steps)eligible&=~(row.last>>(128-step));
            Word result=0;
            while(eligible) {
                int i=first_one(eligible);
                result|=Word(1)<<i;
                eligible&=~(row.deleted<<i);
            }
            row.last=result;
        }
    }
};
