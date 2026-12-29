// Check the open interval bound against the legal moves, without using
// algebraic row recurrences to generate any of the entries.
// Table and move loops are adapted from check_gaps.cpp in this directory.
#include <array>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <string>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Row = std::vector<unsigned char>;

// Keep the current row, the two preceding rows and the small triangle
// needed when b-a < a. Zero in a slot denotes absence of that pile.
struct Table {
    int top;
    Row cur, prev, old;
    std::vector<Row> triangle;
    Table(int a, int b):top(a),cur(b+1),prev(b+1),old(b+1),triangle(a+1){}
    void save(int a) {
        triangle[a].assign(cur.begin()+a, cur.begin()+top+1);
        old.swap(prev);
        prev.swap(cur);
    }
    unsigned char at(int a,int b) const {
        if (b>=a) return cur[b];
        return triangle[b][a-b];
    }
};

// Exhaust an entire period, across both parities of the third entry.
int onset(int i) {
    int m=i-(i%2==0);
    return m*(2*((m+8)/6))+(i-m);
}

void period(int a,int B,const Row& row) {
    int i=a/2,start=2*onset(i);
    assert(start+8*i-1<=B);
    for(int p=start;p<start+4*i;++p)assert(row[p]==row[p+4*i]);
}



static constexpr int depth=2;
using Rows=std::array<Row,depth+1>;

struct Slice {
    int i;
    const Rows& bits;
    bool e(int r,int x) const { return bits.at(r-i+depth).at(2*x); }
    bool h(int r,int x) const { return bits.at(r-i+depth).at(2*x+1); }
    bool left(int r,int x) const {
        return e(r,x)&&!e(r,x+1)&&!e(r,x+2);
    }
    bool right(int r,int x) const {
        return !e(r,x)&&!e(r,x+1)&&!e(r,x+2)&&e(r,x+3);
    }
    bool gap(int r,int x) const {
        return !e(r,x+1)&&!e(r,x+2)&&(e(r,x)||e(r,x+3));
    }
    bool need(int r,int x) const {
        bool a=left(r,x+r+1),b=right(r,x+r-1);
        assert(!a||!b);
        return a||b;
    }
    int amount(int r,int y) const {
        int value=left(r,y+r-1)+left(r,y+r);
        for(int u=y;u<y+r-1;++u) value+=gap(r,u);
        return value;
    }
};

struct Stats {
    long long cells=0, marks=0, residual=0, pairs=0, open=0, filtered=0, tight=0, intervals=0;
    long long first=0,second=0,unique=0,local=0,relays=0;
};

int tally(int r,int q,const Slice& s,Stats& stats) {
    const int a=q*r-1,b=a+r-2;
    auto H=[&](int row,int j){return s.h(row,j);};
    auto E=[&](int row,int j){return s.e(row,j);};
    auto strike=[&](int row,int j){return H(row,j)!=H(row,j+2);};
    auto upper=[&](int j){return strike(r-1,j)||(H(r-1,j+1)&&strike(r-2,j));};
    int own=0,paid=0,arrived=0,marks=0,last=-1,prev=-2;
    Row used(r+2);
    ++stats.open;
    for(int j=a-1;j<=b+1;++j)own+=strike(r,j);
    for(int j=a;j<=b;++j) {
        ++stats.cells;
        if(H(r-1,j)&&H(r-1,j+2)&&H(r-2,j+1)){
            assert(E(r,j+2)!=E(r,j+3));
            ++stats.relays;
        }
        if(s.gap(r,j)){
            ++marks;++stats.marks;
            if(H(r,j)||H(r,j+1)||H(r,j+2)) {
                int pay=H(r,j+1)?(E(r,j)?j-1:j+1):j;
                assert(strike(r,pay));
                assert(!used.at(pay-a+1));
                used.at(pay-a+1)=1;
                ++paid;
            } else {
                assert(E(r,j+2-r));
                if(prev>=0){
                    ++stats.pairs;
                    assert(prev+1<j&&last>=prev);
                    bool middle=false,lower=false;
                    for(int u=prev;u<j;u++){
                        middle|=strike(r-1,u);
                        lower|=H(r-1,u+1)&&strike(r-2,u);
                    }
                    assert(middle||lower);
                    stats.first+=middle&&!lower;
                    stats.second+=lower&&!middle;
                    stats.unique+=middle&&lower;
                }
                ++stats.residual;
                prev=j;
            }
        }
        if(j<b) {
            if(upper(j)){
                ++arrived;
                last=j;
            }
            if(strike(r-2,j)&&!upper(j))++stats.filtered;
        }
    }
    assert(paid<=own&&marks-paid<=arrived+1);
    assert(s.amount(r,a)<=2+own+arrived);
    stats.local+=paid;
    if(marks==1+own+arrived)++stats.tight;
    // All subintervals in the small rows. Count the clipped endpoints anew.
    if(r<=50){
        for(int lo=a;lo<=b;lo++) {
            int g=0,d=strike(r,lo-1)+strike(r,lo),v=0;
            for(int hi=lo;hi<=b;hi++){
                g+=s.gap(r,hi);
                d+=strike(r,hi+1);
                if(hi>lo)v+=upper(hi-1);
                assert(g<=1+d+v);
                ++stats.intervals;
            }
        }
    }
    return 2+own+arrived;
}

void check(int r,const Table& tab,const Rows& rows){
    const Slice s{r,rows};
    Stats stats;
    int k=(r+1)/2,T=(k+2)/3+1,seventh=(k+6)/7;
    int q0=2*seventh+1,start=q0*r-1,finish=2*r*T+1;
    int left=0,other=0,V=0;
    for(int q=3;q<2*T;q+=2){
        if(r>440&&q!=q0)continue;
        int amount=tally(r,q,s,stats);
        if(q==q0)left=amount;
    }
    if(r%2==0&&r>=10) {
        for(int j=1;j<k-1;j++)V+=s.e(r,finish-1+2*j)!=s.e(r,finish+1+2*j);
        auto G=[&](int x){return x/r%2 && !s.h(r-1,x) && !tab.prev.at(2*x+1);};
        for(int y=start;y<finish;y++) {
            int u=y+r;
            bool a=s.gap(r-1,u);
            bool b=!s.e(r-1,u+1)&&G(u+2)&&(!G(u)||G(u-1));
            bool c=!s.e(r-1,u+2)&&G(u-1)&&!G(u+1);
            other+=a||b||c;
        }
        assert(V<=left+other);
    }
    std::printf("%d %d %d %d %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
       r,V,left,other,stats.open,stats.cells,stats.marks,stats.residual,stats.pairs,stats.filtered,
       stats.tight,stats.intervals,stats.first,stats.second,stats.unique,stats.local,stats.relays);
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+40*n+40;
    Rows rows;
    Table unit(A,B), twoOnes(A,B), seed(A,B);
    // At a=0 these are (1,b), (1,1,b) and (1,2,b).
    for (int b=0;b<=B;++b) {
        unit.cur[b]=!(b && unit.cur[b-1]);
        twoOnes.cur[b]=!(unit.cur[b] || (b && twoOnes.cur[b-1]));
        seed.cur[b]=!(twoOnes.cur[b] || (b && seed.cur[b-1])
                           || (b>=2 && seed.cur[b-2]));
    }
    unit.save(0); twoOnes.save(0); seed.save(0);
    for(int a=1;a<=A;++a) {
        for(int b=a;b<=B;++b) {
            // Evaluate the full move lists on (1,a,b), (1,1,a,b),
            // and (1,2,a,b). Duplicated moves may be evaluated twice.
            unit.cur[b]=!(unit.prev[b] || unit.at(a,b-1) || unit.at(a,b-a));
            twoOnes.cur[b]=!(unit.cur[b] || twoOnes.prev[b]
                               || twoOnes.at(a,b-1) || twoOnes.at(a,b-a));
            // If a or b is 1, subtracting it from 2 already occurs
            // as the move on the first two piles.
            seed.cur[b]=!(twoOnes.cur[b] || seed.prev[b] || seed.at(a,b-1)
                           || (a>=2 && seed.old[b]) || (b>=2 && seed.at(a,b-2))
                           || seed.at(a,b-a));
        }
        if(a>=14)period(a,B,seed.cur);
        if(a%2==0) {
            for(int j=0;j<depth;j++)rows[j].swap(rows[j+1]);
            rows[depth]=seed.cur;
        }
        if(a%2==0 && a>=10)check(a/2,seed,rows);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
