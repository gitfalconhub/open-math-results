// Modular possibility-set certificate for Bacher's game. Q and T are multiples of 64.
#include "game.hpp"
#include <cassert>
#include <numeric>

struct Interval {
    Word low = 0, high = 0; // Bits forced P, resp. allowed P.
    bool operator==(const Interval& b) const { return low == b.low && high == b.high; }
};

#ifdef VALIDATE
#include "audit.hpp"
#endif

Interval block(const Row& row, Interval prev, Interval ext) {
    // ext.high means every core follower could be N; ext.low means every core
    // follower must be N. Differences within the block are processed in order.
    Word alive=ext.high, forced=ext.low;
    for(int a : row.core) {
        alive &= ~(prev.low >> (64-a));
        forced &= ~(prev.high >> (64-a));
    }
    Interval result;
    while(alive) {
        int j=__builtin_ctzll(alive);
        Word bit=Word(1)<<j;
        Word forbidden=row.differences<<j;
        result.high |= bit;
        if(forced & bit) {
            result.low |= bit;
            alive &= ~forbidden;
        } else {
            alive &= ~bit;
        }
        forced &= ~forbidden;
    }
    return result;
}

void compress(std::vector<Interval>& b) {
    int size=b.size(), original=size;
    for(int factor=2; factor<=original; ++factor) {
        if(original%factor) continue;
        while(size%factor==0) {
            int sub=size/factor;
            bool repeated=true;
            for(int j=sub;j<size && repeated;++j) repeated=(b[j]==b[j-sub]);
            if(!repeated)break;
            size=sub;
        }
        while(original%factor==0) original/=factor;
    }
    if(int(b.size())!=size) {
        b.resize(size);
        b.shrink_to_fit();
    }
}


#ifndef VALIDATE
#error Build this verifier with -DVALIDATE.
#endif
#ifdef NDEBUG
#error Assertions are required.
#endif
constexpr int period=2882880, start=4194304;
constexpr int offset=247808;
constexpr int residues[]={1382656,1469056,1490176,1772416,1954688,2080640};

bool predicted(int x) {
    if(x==offset) return true;
    for(int r:residues) if(x%period==r)return true;
    return false;
}

// Capture the full collection, the proper tests including x, the same
// tests omitting pile 1, and those omitting pile 32. The last two
// permit an exact scaling check on otherwise uncertain bits.
struct Results {
    Interval full, proper, withoutOne, withoutLast, other;
};
std::vector<Results> table((start+period)/64);

template<class F>
void record_block(int x, const std::array<int,64>& top, F get) {
    const Interval all{~Word(0),~Word(0)};
    Results r{all,all,all,all,all};
    auto add=[](Interval& v,Interval q){v.low&=q.low;v.high&=q.high;};
    for(int m=1;m<64;++m) {
        Interval q=get(top[m]);
        add(r.full,q);
        if(m!=63)add(r.proper,q);
        if(!(m&1))add(r.withoutOne,q);
        if(!(m&32))add(r.withoutLast,q);
        if(m!=63 && m!=62)add(r.other,q);
    }
    table.at(x/64)=r;
}

void classify() {
    int exact=0, forced=0, undecided=0, kept=0, prefix=0, exceptions=0;
    auto flag=[](Word value,int x)->bool{return (value>>(x%64))&1;};
    for(int x=1;x<start+period;++x) {
        if(x<=32 && (x&(x-1))==0)continue;
        const Results& r=table.at(x/64);
        // For every entry outside the seed, some subset wins.
        audit::require(!flag(r.full.high,x));
        if(x<start) {
            bool f=flag(r.proper.low,x);
            audit::require(f==flag(r.proper.high,x) && f==predicted(x));
            if(f){++exact; std::printf("early %d\n",x);}
        } else {
            bool may=flag(r.proper.high,x), must=flag(r.proper.low,x);
            if(must)++forced;
            if(may && !must)++undecided;
            if(may) {
                audit::require(x%2==0);
                // x/2 increases by period after two traversals. The two
                // lifts below and their translates exhaust every possibility.
                bool can=false, always=true;
                for(int p=0;p<2;++p) {
                    int half=(x+p*period)/2;
                    int idx=start+((half%period+period-start%period)%period);
                    const Interval& a=table.at(idx/64).withoutLast;
                    can |= flag(a.high,idx);always &= flag(a.low,idx);
                    // Check all initial, nonperiodic half-arguments too.
                    for(int z=half;z<start;z+=period){
                        const auto& b=table.at(z/64).withoutLast;
                        can |= flag(b.high,z);always &= flag(b.low,z);
                    }
                }
                if(!must)std::printf("residue %d scaled possibilities %d %d\n",x%period,always,can);
                may &= can;
                // Mask 62 is the sole omitted proper test in other.
                must |= always && flag(r.other.low,x);
            }
            audit::require(may==must && must==predicted(x));
            if(must){++kept; std::printf("progression %d\n",x%period);}
        }
        // Independent by-product for adding x to {1,2,4,8,16}.
        if(x==32)continue;
        const auto& v=r.withoutLast;
        bool ok=flag(v.low,x);
        audit::require(ok==flag(v.high,x));
        int ref=start+((x%6720+6720-start%6720)%6720);
        bool base=flag(table.at(ref/64).withoutLast.low,ref);
        if(x>=start && x<start+6720 && base)++prefix;
        if(ok!=base){
            audit::require(x<=608);
            ++exceptions; std::printf("prefix exception %d actual %d\n",x,ok);
        }
    }
    audit::require(period%6720==0 && exact==7 && forced==5 && undecided==4 && kept==6 && prefix==113);
    std::printf("first five: %d eventual classes modulo 6720, %d exceptions\n",prefix,exceptions);
    std::printf("proper tests: %d early, %d forced + %d undecided -> %d classes\n",exact,forced,undecided,kept);
    std::puts("PASS: every distinct extension fails, all proper-subset survivors classified.");
}
int main() {
    int card=6;
    assert(period>0 && period%64==0 && start>=64 && start%64==0);
    int words=period/64;
    std::array<int,64> top{};
    top.fill(-1);
    for(int mask=1;mask<64;++mask) {
        if(__builtin_popcount(unsigned(mask))>card)continue;
        State core;
        for(int j=0;j<6;++j)if(mask>>j&1)core.push_back(1<<j);
        top[mask]=row_for(core);
    }
#ifdef VALIDATE
    audit::initial(top);
#endif
    auto emit=[&](int x){record_block(x,top,[](int id){return Interval{rows[id].value,rows[id].value};});};
    emit(0);
    for(int base=64;base<start;base+=64) {
        for(Row& row : rows) {
            Word ext=~Word(0);
            for(int d:row.children)ext &= ~rows[d].value;
            Word prev=row.value;
            row.value=block(row,{prev,prev},{ext,ext}).low;
#ifdef VALIDATE
            audit::exact(row,prev,row.value,ext);
#endif
        }
        emit(base);
    }
    std::vector<std::vector<Interval>> bounds(rows.size());
    std::vector<int> uses(rows.size());
    for(int id:top)if(id>=0)++uses[id];
    for(const Row& row:rows)for(int d:row.children)++uses[d];
    size_t live=0,peak=0;
    for(size_t id=0;id<rows.size();++id) {
        const Row& row=rows[id];
        // ext may be computed at a divisor of Q if all children repeat sooner.
        int ewords=1;
        for(int d:row.children)ewords=std::lcm(ewords,int(bounds[d].size()));
        std::vector<Interval> ext(ewords,{~Word(0),~Word(0)});
        for(int d:row.children) {
            const auto& b=bounds[d];
            int k=b.size();
            for(int j=0;j<ewords;j+=k)for(int i=0;i<k;++i) {
                ext[j+i].low &= ~b[i].high;
                ext[j+i].high &= ~b[i].low;
            }
        }
#ifdef VALIDATE
        audit::external(row,bounds,ext);
#endif
        for(int d:row.children) if(--uses[d]==0) {
            live-=bounds[d].size();
            std::vector<Interval>().swap(bounds[d]);
        }

        auto& b=bounds[id];
        b.resize(words);
        Interval prev{row.value,row.value};
        for(int j=0;j<words;j+=ewords)for(int i=0;i<ewords;++i)
            b[j+i]=prev=block(row,prev,ext[i]);
        // A new incoming boundary can add possibilities at the beginning of the
        // period. Propagate the union until one word is unchanged; the suffix
        // then still satisfies the induction condition from its old boundary.
        int j=0, ei=0;
        while(true) {
            Interval next=block(row,prev,ext[ei]);
            next.low &= b[j].low;
            next.high |= b[j].high;
            if(next==b[j])break;
            b[j]=prev=next;
            if(++j==words)j=0;
            if(++ei==ewords)ei=0;
        }
        compress(b);
#ifdef VALIDATE
        audit::periodic(row,b,ext);
#endif
        live+=b.size();
        peak=std::max(peak,live);
    }
    for(int i=0;i<words;++i)
        record_block(start+i*64,top,[&](int id){const auto& b=bounds[id]; return b.at(i%b.size());});
    std::printf("threshold %d, modulus %d, core rows %zu, peak compressed words %zu\n",start,period,rows.size(),peak);
    classify();
}
