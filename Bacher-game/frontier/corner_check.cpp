// Compare the diagonal formulas with direct legal-move enumeration.
// Move table from fast_check.cpp in this directory.
// c++ -O3 -std=c++17 corner_check.cpp -o corner_check
// ./corner_check 3200
#ifdef NDEBUG
#error Assertions must be enabled
#endif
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

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):320;
    if(n<12 || n>5600) return 2;
    const int A=2*n+10, B=A;
    int zeros=0,ones=0,slots=0;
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
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    auto P=[&](int a,int b) { if(a>b)std::swap(a,b);
        return bool(seed.triangle.at(a).at(b-a));};
    auto E=[&](int i,int j){return P(2*i,2*j);};
    auto H=[&](int i,int j){return P(2*i,2*j+1);};
    auto D=[&](int i,int j){return P(2*i+1,2*j+1);};
    for(int b=2;b<=n;++b)assert(E(b,b)==(b%4==3));
    for(int i=4;i<=n;i+=4){
        bool d=D(i,i+2);
        ones+=d;zeros+=!d;
        assert(H(i-1,i) && D(i,i) && E(i,i+1) && H(i+1,i+1));
        assert(d==H(i-1,i+2) && d==E(i,i+3));
        assert(d==H(i+2,i+2) && !D(i+2,i+2));
        assert(d==D(i+2,i+3) && d==E(i+2,i+4));
        assert(D(i+1,i+2)!=d && E(i+1,i+3)!=d && H(i+1,i+3)==d);
        assert(!D(i+1,i+3) && !E(i+2,i+3) && H(i+2,i+3)!=d);
        assert(E(i+3,i+3) && H(i+3,i+4));
        ++slots;
    }
    int error=0,low=0,high=0,minSlope=0,maxSlope=0;
    for(int x=8;x<2*n;++x) {
        // Track the two extrema over every interval starting from 8 onwards.
        error+=P(x,x)!=P(x+1,x+1) ? 1 : -1;
        if(x%8==7) {
            assert(error==0);
            assert(P(x,x)!=P(x-6,x-2));
        }
        minSlope=std::min(minSlope,error-high);
        maxSlope=std::max(maxSlope,error-low);
        low=std::min(low,error);
        high=std::max(high,error);
    }
    assert(minSlope==-3 && maxSlope==3);
    std::printf("edges %d, min and max of twice changes minus length %d %d\n",
                2*n-8,minSlope,maxSlope);
    std::printf("even diagonals %d, four-row blocks %d, d=0 %d, d=1 %d\n",n-1,slots,zeros,ones);
}
