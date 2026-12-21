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
int main(int argc,char** argv) {
    if(argc!=10) {std::cerr<<"usage: extensions min_x max_x max_core_size a b c d e f\n";return 2;}
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]),card=std::stoi(argv[3]);
    Core seed;
    for(int i=4;i<10;++i)seed.push_back(std::stoi(argv[i]));
    if(!std::is_sorted(seed.begin(),seed.end()) || seed.front()<1 || seed.back()>=128 ||
       std::adjacent_find(seed.begin(),seed.end())!=seed.end() || card>6 || card<1 ||
       lo<1 || hi<lo) return 2;
    SmallTable base(seed);
    Rows model{base,seed.back(),{},{}};
    std::array<std::vector<int>,7> tops;
    std::map<int,Core> names; std::map<int,int> exempt;
    for(int mask=1;mask<64;++mask) {
        Core core;
        for(int i=0;i<6;++i)if(mask>>i&1)core.push_back(seed[i]);
        if(!base.loses(core)) {std::cerr<<"supplied seed is not hereditary\n";return 2;}
        if(int(core.size())<=card) {
            int id=model.add(core); tops[core.size()].push_back(id); names[id]=core;
        }
    }
    std::cerr<<"core rows "<<model.rows.size()<<" base bytes "<<base.bits.size()*8<<'\n';
    std::array<std::uint64_t,8> counts{};
    for(int start=0;start<=hi;start+=128) {
        if(start)model.advance();
        if(start+127<lo)continue;
        Word valid=~Word(0);
        for(int i=0;i<128;++i)if(start+i<lo || start+i>hi ||
              std::binary_search(seed.begin(),seed.end(),start+i)) valid&=~(Word(1)<<i);
        for(int k=1;k<=card;++k) {
            if(k==4 && std::getenv("STATS")) {
                for(int id:tops[k])exempt[id]+=bit_count(valid & model.rows[id].last);
            }
            for(int id:tops[k])valid&=model.rows[id].last;
            counts[k+1]+=bit_count(valid);
        }
        while(valid) {
            int i=first_one(valid);
            std::cout<<"passes through "<<card+1<<" at "<<start+i<<std::endl; return 0;
            valid&=valid-1;
        }
    }
    for(auto [id,total]:exempt) { std::cerr<<"survivals "<<total<<" core"; for(int v:names[id])std::cerr<<" "<<v; std::cerr<<"\n"; }
    for(int k=2;k<=card+1;++k)std::cerr<<"through "<<k<<" : "<<counts[k]<<'\n';
    return 0;
}
