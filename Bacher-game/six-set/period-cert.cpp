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

int main(int argc,char**argv) {
    int period=argc>1 ? std::atoi(argv[1]):6720;
    int start=argc>2 ? std::atoi(argv[2]):65536;
    int card=argc>3 ? std::atoi(argv[3]):3;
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
    size_t early=0;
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
        bool pass=true;
        for(int id:top)if(id>=0 && !(rows[id].value&1))pass=false;
        early+=pass;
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
    int excluded=0,passed=0;
    for(int i=0;i<words;++i) {
        bool no=false,yes=true;
        for(int id:top)if(id>=0) {
            const auto& b=bounds[id];
            Interval r=b[i%b.size()];
            no |= !(r.high&1);
            yes &= (r.low&1);
        }
        excluded+=no;
        passed+=yes;
        if(!no && argc>4) std::printf("unexcluded residue %lld\n",(static_cast<long long>(start)+64LL*i)%period);
    }
    std::printf("threshold %d, modulus %d, core card %d, core rows %zu, peak compressed words %zu\n",start,period,card,rows.size(),peak);
    std::printf("early passing %zu of %d; residues excluded %d of %d; residues all forced P %d of %d\n",early,(start-1)/64,excluded,words,passed,words);
#ifdef VALIDATE
    std::puts("Verified initial minimax proofs, all core transitions, every exact prefix word, and every periodic interval.");
#endif
    return 0;
}
