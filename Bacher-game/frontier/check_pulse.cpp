// Count persistent adjacent changes directly from legal game moves.
// The triangle, period and move loops are from fast_check.cpp in this directory.
// Build with c++ -O3 -std=c++17. Use a maximum k from 12 to 1800.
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


void check(int k,const Table& t,const std::string& prev) {
    int i=2*k,q=k/3,b=2*q+2;
    auto w=[&](int n,int r){return bool(t.cur[4*(i*n+r)]);};
    auto u=[&](int r){return w(q-1,r);};
    auto v=[&](int r){return w(q,r);};
    auto f=[&](int r){return w(q+1,r);};
    auto g=[&](int r){return r+2*q<k-1 && prev.at(r+2*q-1)=='1';};
    auto fill=[&](int r){return bool(t.prev[2*((b-1)*i+2*r)-3]);};
    auto same=[&](int r){return u(r)==v(r) && v(r)==f(r);};
    auto kept=[&](int r){return same(r) && same(r+1) && u(r)!=u(r+1);};
    auto spike=[&](int j,int r){return !w(j,r-1) && w(j,r) && !w(j,r+1);};
    auto joint=[&](int r){return kept(r-1) && kept(r) && u(r);};
    int changes=0,stable=0,confirmed=0;
    for(int r=1;r<k-1;r++){
        changes+=u(r)!=u(r+1);stable+=kept(r);
        if(k%3 && r>=22 && r+14<=k-b) {
            bool pre=v(r-2) && !g(r-2) && spike(q,r) && g(r) && !fill(r);
            if(pre){assert(spike(q-1,r));confirmed++;}
        }
    }
    int only=0,all=0,first=0;
    // Low to high bits of each mask refer to centers 22, 26, 30, 34.
    for(int j=0;j<4;j++){
        int r=22+4*j;
        if(r+1>=k)continue;
        if(spike(q-1,r))only|=1<<j;
        if(joint(r))all|=1<<j;
        if(w(1,r) && !w(1,r+1))first|=1<<j;
    }
    std::printf("%d %d %d %d %d %d %d\n",k,changes,stable,
        confirmed,only,all,first);
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<12 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+16*n;
    std::string prior;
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
        // Independent move check of the six finite signs for N >= 36.
        if(n>=36) {
            if(a==108)assert(seed.cur[2156]);
            if(a==112)assert(seed.cur[2456]);
            if(a==120)assert(seed.cur[2625]);
            if(a==124)assert(seed.cur[2972]);
            if(a==128)assert(seed.cur[3064]);
            if(a==136)assert(seed.cur[3521]);
        }
        if(a>=14)period(a,B,seed.cur);
        if(a%4==0 && a>=44) {
            int k=a/4;
            if(k>=12)check(k,seed,prior);
            prior.clear();
            for(int j=1;j<k;j++)prior+=char('0'+seed.cur[4*(2*k*(k/3+1)+j)]);
        }
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
