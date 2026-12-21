#include "base.hpp"
#include <numeric>
#include <limits>
#include <set>
#include <fstream>
#include <string>
struct Interval {
    Word low = 0, high = 0; // Bits forced P, resp. allowed P.
    bool operator==(const Interval& b) const { return low == b.low && high == b.high; }
};

#ifdef VALIDATE
#include "s80-audit.hpp"
#endif

Interval block(const Row& row, Interval prev, Interval ext) {
    // ext.high means every core follower could be N; ext.low means every core
    // follower must be N. Differences within the block are processed in order.
    Word alive=ext.high, forced=ext.low;
    for(int a : row.steps) {
        alive &= ~(prev.low >> (128-a));
        forced &= ~(prev.high >> (128-a));
    }
    Interval result;
    while(alive) {
        int j=first_one(alive);
        Word bit=Word(1)<<j;
        Word forbidden=row.deleted<<j;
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

int main(int argc,char** argv) {
    if(argc<3)return 2;
    const int period=std::stoi(argv[1]),start=std::stoi(argv[2]);
    int card=argc>3?std::stoi(argv[3]):4;
    if(period%128 || start%128 || period<=0 || start<128 || card<1 || card>4)return 2;
    const int words=period/128;
    const Core seed={1,2,4,8,32,80};
    SmallTable base(seed); Rows model{base,80,{},{}};
    std::array<int,64> top;top.fill(-1);
    for(int mask=1;mask<64;++mask){
        Core c;for(int j=0;j<6;++j)if(mask>>j&1)c.push_back(seed[j]);
        if(!base.loses(c))return 2;
        if(int(c.size())<=card)top[mask]=model.add(c);
    }
    auto &rows=model.rows;
#ifdef VALIDATE
    audit::initial(model,top,seed);
#endif
    size_t early=0;
    for(int off=0;off<start;off+=128){
        if(off) {
#ifdef VALIDATE
            for(auto& row:rows) {
                Word ext=~Word(0);
                for(int d:row.children)ext &= ~rows[d].last;
                Word old=row.last;
                row.last=block(row,{old,old},{ext,ext}).low;
                audit::exact(row, old, row.last, ext);
            }
#else
            model.advance();
#endif
        }
        Word pass=~Word(0);
        for(int id:top)if(id>=0)pass&=rows[id].last;
        if(off==0){pass &= ~Word(1);for(int v:seed)pass&=~(Word(1)<<v);}
        early+=bit_count(pass);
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
        Interval prev{row.last,row.last};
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
    size_t possible=0,forced=0;
    std::ofstream out;
    if(argc>4)out.open(argv[4]);
    for(int i=0;i<words;++i){
        Word may=~Word(0),must=~Word(0);
        for(int id:top)if(id>=0){
            const auto& v=bounds[id];
            may &= v[i%v.size()].high;
            must &= v[i%v.size()].low;
        }
        possible+=bit_count(may);forced+=bit_count(must);
        if(out)while(may){int j=first_one(may);out<<(start+128*i+j)%period<<'\n';may&=may-1;}
    }
    std::cout<<"period "<<period<<" threshold "<<start<<" maxcore "<<card<<" rows "<<rows.size()<<" early "<<early<<" possible "<<possible<<" forced "<<forced<<" peak_interval_bytes "<<32*peak<<'\n';
    return 0;
}
