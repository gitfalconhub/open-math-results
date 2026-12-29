// Test the suffix variation estimate directly from legal game moves.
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

void check(int k,const Table& t) {
    assert(k>=37 && k%3==1);
    const int i=2*k, q=k/3, start=q+2;
    auto w=[&](int j,int r){return bool(t.cur.at(4*(i*j+r)));};
    auto u=[&](int r){return w(q-1,r);};
    auto f=[&](int r){return w(q+1,r);};
    // Also compare to the later reading in the definition of F.
    int changes=0, errors=0, lost=0;
    std::string old, final;
    for(int r=1;r<k;r++) {
        old+=char('0'+u(r));final+=char('0'+f(r));
        assert(f(r)==w(q+2,r));
        if(r>1)changes+=u(r)!=u(r-1);
        if(r<start)continue;
        errors+=f(r)!=u(r);
        assert(f(r)==w(q,r));
        if(r==start)continue;
        if(f(r)!=f(r-1))assert(f(r)==u(r));
        lost+=u(r-1)!=u(r) && f(r-1)==f(r) && f(r)==u(r);
    }
    int slots=0;
    for(int a=start;a<k;a++) {
        int early=0, late=0, erased=0;
        for(int b=a+1;b<k;b++) {
            early+=u(b)!=u(b-1);
            late+=f(b)!=f(b-1);
            erased+=u(b-1)!=u(b) && f(b-1)==f(b) && f(b)==u(b);
            assert(late+(f(b)!=u(b))+2*erased==early+(f(a)!=u(a)));
            assert(late<=early+1);
            slots++;
        }
    }
    std::printf("%d %d %d %d %d %s %s\n",k,changes,errors,lost,
        slots,old.c_str(),final.c_str());
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<12 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+16*n;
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
        if(a%4==0 && a>=148 && (a/4)%3==1)check(a/4,seed);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
