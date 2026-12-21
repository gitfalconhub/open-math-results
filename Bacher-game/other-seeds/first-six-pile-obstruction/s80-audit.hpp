#include "labeled-box.hpp"

namespace audit {
void require(bool condition) {
    if (!condition) throw std::runtime_error("Bacher certificate failed verification");
}

// Use ordered pairs of distinct indices and construct the new multiset from
// scratch. This enumeration is separate from the producer's followers().
std::set<Core> next(const Core& s) {
    std::set<Core> result;
    for (size_t i=0;i<s.size();++i) for (size_t j=0;j<s.size();++j) {
        if (i==j || s[i]<s[j]) continue;
        Core t;
        for(size_t k=0;k<s.size();++k) if(k!=i) t.push_back(s[k]);
        if(s[i]!=s[j]) t.push_back(s[i]-s[j]);
        std::sort(t.begin(),t.end());result.insert(t);
    }
    return result;
}
bool contains(Interval outer, Interval inner) {
    return !(outer.low & ~inner.low) && !(inner.high & ~outer.high);
}

void initial(const Rows& model,const std::array<int,64>& top,const Core& seed){
    LabeledBox<7>::Position bounds{};
    std::copy(seed.begin(),seed.end(),bounds.begin());
    bounds.back()=seed.back();
    LabeledBox<7> brute(bounds);
    auto loses=[&](Core s){
        std::sort(s.begin(),s.end());
        LabeledBox<7>::Position q{};
        std::copy(s.begin(),s.end(),q.end()-s.size());
        return !brute.wins(q);
    };
    for(const auto& [core,id]:model.index){
        const auto& row=model.rows[id];
        std::set<int> wanted;
        for(const Core& child:next(core)) {
            int child_id=model.index.at(child);
            require(child_id<id);wanted.insert(child_id);
        }
        require(wanted==std::set<int>(row.children.begin(),row.children.end()));
        std::set<int> steps(core.begin(),core.end());
        require(std::vector<int>(steps.begin(),steps.end())==row.steps);
        for(int x=1;x<128;++x){
            bool expected=true;
            if(x<=seed.back()){
                Core full=core;full.push_back(x);expected=loses(full);
            }else{
                for(int d:wanted)if((model.rows[d].last>>x)&1)expected=false;
                for(int a:core)if((row.last>>(x-a))&1)expected=false;
            }
            require(expected==bool((row.last>>x)&1));
        }
    }
    for(int mask=1;mask<64;++mask){
        Core core;for(int j=0;j<6;++j)if(mask>>j&1)core.push_back(seed[j]);
        require(loses(core));
        if(top[mask]>=0)require(model.index.at(core)==top[mask]);
    }
}
void exact(const Row& row, Word prev, Word computed, Word no_external_p) {
    Word required=no_external_p;
    for(int a:row.steps)
        required &= ~((computed<<a)|(prev>>(128-a)));
    require(required==computed);
}

// Check closure against the game rule using wordwise equations. If a coarse
// output box loses within-block correlations, recompute the image one bit at
// a time, independently of the low-bit deletion loop used by the producer.
void edge(const Row& row, Interval pred, Interval out, Interval ext) {
    require(!(pred.low & ~pred.high) && !(out.low & ~out.high) && !(ext.low & ~ext.high));
    Word mandatory=ext.low,possible=ext.high;
    for(int a:row.steps) {
        mandatory &= ~((out.high<<a)|(pred.high>>(128-a)));
        possible &= ~((out.low<<a)|(pred.low>>(128-a)));
    }
    if(contains(out,{mandatory,possible}))return;
    Interval direct{};
    for(int j=0;j<128;++j) {
        const Word bit=Word(1)<<j;
        bool must=bool(ext.low & bit),may=bool(ext.high & bit);
        for(int a:row.steps) {
            int k=j-a;
            const Interval& source=k<0?pred:direct;
            Word old=Word(1)<<(k<0?k+128:k);
            if(source.high&old)must=false;
            if(source.low&old)may=false;
        }
        if(must)direct.low|=bit;
        if(may)direct.high|=bit;
    }
    require(contains(out,direct));
}

void external(const Row& row, const std::vector<std::vector<Interval>>& bounds,
              const std::vector<Interval>& ext) {
    for(size_t j=0;j<ext.size();++j) {
        Word one_child_must=0,one_child_may=0;
        for(int d:row.children) {
            const auto& child=bounds[d];
            require(ext.size()%child.size()==0);
            const auto& label=child[j%child.size()];
            one_child_must |= label.low;
            one_child_may |= label.high;
        }
        require(ext[j].high==~one_child_must && ext[j].low==~one_child_may);
    }
}

void periodic(const Row& row, const std::vector<Interval>& b,
              const std::vector<Interval>& ext) {
    int length=std::lcm(int(b.size()),int(ext.size()));
    edge(row,{row.last,row.last},b[0],ext[0]);
    for(int i=0;i<length;++i)
        edge(row,b[(i+b.size()-1)%b.size()],b[i%b.size()],ext[i%ext.size()]);
}
}
