// Checks the producer's data against the game rule and the inductive invariant.
// This file requires State, Word, Row, Interval and the small-position map.
#include <stdexcept>

namespace audit {
void require(bool condition) {
    if (!condition) throw std::runtime_error("Bacher certificate failed verification");
}

// Use ordered pairs of distinct indices and construct the new multiset from
// scratch. This enumeration is separate from the producer's followers().
std::set<State> next(const State& s) {
    std::set<State> result;
    for (size_t i=0;i<s.size();++i) for (size_t j=0;j<s.size();++j) {
        if (i==j || s[i]<s[j]) continue;
        State t;
        for(size_t k=0;k<s.size();++k) if(k!=i) t.push_back(s[k]);
        if(s[i]!=s[j]) t.push_back(s[i]-s[j]);
        std::sort(t.begin(),t.end());result.insert(t);
    }
    return result;
}
Word base_key(const State& s) {
    Word key=0;
    for(int a:s) { require(a>0 && a<=32); key=(key<<6)|Word(a); }
    return key;
}
bool contains(Interval outer, Interval inner) {
    return !(outer.low & ~inner.low) && !(inner.high & ~outer.high);
}

void initial(const std::array<int,64>& top) {
    for(const auto& entry:small) {
        State s;
        for(Word k=entry.first;k;k>>=6) s.push_back(int(k&63));
        std::reverse(s.begin(),s.end());
        require(!s.empty() && std::is_sorted(s.begin(),s.end()) && base_key(s)==entry.first);
        bool winning_reply=false;
        for(const State& t:next(s)) {
            const auto child=small.find(base_key(t));
            if(entry.second)require(child!=small.end() && !child->second);
            if(child!=small.end() && child->second)winning_reply=true;
        }
        require(entry.second != winning_reply);
    }
    for(const auto& entry:ids) {
        const State& s=entry.first;
        int id=entry.second;
        const Row& row=rows[id];
        std::set<int> required;
        for(const State& child:next(s)) {
            int cid=ids.at(child);
            require(cid<id);required.insert(cid);
        }
        require(required==std::set<int>(row.children.begin(),row.children.end()));
        const std::set<int> distinct(s.begin(),s.end());
        require(std::vector<int>(distinct.begin(),distinct.end())==row.core);
        for(int x=1;x<64;++x) {
            bool expected=true;
            if(x<=32) {
                State position=s;position.push_back(x);std::sort(position.begin(),position.end());
                expected=small.at(base_key(position));
            } else {
                for(int child:required) if((rows[child].value>>x)&1)expected=false;
                for(int a:s) if((row.value>>(x-a))&1)expected=false;
            }
            require(expected==bool((row.value>>x)&1));
        }
    }
    for(int m=1;m<64;++m) if(top[m]>=0) {
        State s;
        for(int j=0;j<6;++j)if(m>>j&1)s.push_back(1<<j);
        require(ids.at(s)==top[m] && small.at(base_key(s)));
    }
}

void exact(const Row& row, Word prev, Word computed, Word no_external_p) {
    Word required=no_external_p;
    for(int a:row.core)
        required &= ~((computed<<a)|(prev>>(64-a)));
    require(required==computed);
}

// Check closure against the game rule using wordwise equations. If a coarse
// output box loses within-block correlations, recompute the image one bit at
// a time, independently of the low-bit deletion loop used by the producer.
void edge(const Row& row, Interval pred, Interval out, Interval ext) {
    require(!(pred.low & ~pred.high) && !(out.low & ~out.high) && !(ext.low & ~ext.high));
    Word mandatory=ext.low,possible=ext.high;
    for(int a:row.core) {
        mandatory &= ~((out.high<<a)|(pred.high>>(64-a)));
        possible &= ~((out.low<<a)|(pred.low>>(64-a)));
    }
    if(contains(out,{mandatory,possible}))return;
    Interval direct{};
    for(int j=0;j<64;++j) {
        const Word bit=Word(1)<<j;
        bool must=bool(ext.low & bit),may=bool(ext.high & bit);
        for(int a:row.core) {
            int k=j-a;
            const Interval& source=k<0?pred:direct;
            Word old=Word(1)<<(k<0?k+64:k);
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
    edge(row,{row.value,row.value},b[0],ext[0]);
    for(int i=0;i<length;++i)
        edge(row,b[(i+b.size()-1)%b.size()],b[i%b.size()],ext[i%ext.size()]);
}
}
