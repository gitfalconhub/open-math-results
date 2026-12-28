// Literal checks on {1,x,k*x,2*c*k*x} for even x, positive c.
// At k=4 also compare both rows (3 and 4) with the unscaled triple.
// c++ -std=c++17 -O3 chain_check.cpp -o chain-check
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Triple = std::array<int,3>;
struct Table {
    int A, B, C;
    std::vector<uint8_t> loses;
    uint64_t count = 0;
    size_t index(int a,int b,int c) const {
        return (size_t(c)*(B+1)+b)*(A+1)+a;
    }
    bool get(Triple v) const {
        if(v[0]>v[1]) std::swap(v[0],v[1]);
        if(v[1]>v[2]) std::swap(v[1],v[2]);
        if(v[0]>v[1]) std::swap(v[0],v[1]);
        assert(0<=v[0] && v[0]<=A && v[1]<=B && v[2]<=C);
        auto a=loses[index(v[0],v[1],v[2])];
        assert(a<=1);
        return a!=0;
    }
    // A zero is an empty slot. For the anchored table there is also
    // a permanent 1. In a tie involving that 1 keep the fixed copy.
    Table(int a,int b,int c,bool anchored):A(a),B(b),C(c),
            loses(size_t(A+1)*(B+1)*(C+1), 2) {
        for(int z=0;z<=C;++z) for(int y=0;y<=std::min(B,z);++y)
        for(int x=0;x<=std::min(A,y);++x){
            const Triple v{x,y,z};
            bool loss=true;
            for(int j=0;j<3 && loss;++j) if(v[j]){
                if(anchored){
                    auto nxt=v;
                    --nxt[j];
                    if(get(nxt)) loss=false;
                }
                for(int i=0;i<j && loss;++i) if(v[i]){
                    auto nxt=v;
                    nxt[j]-=v[i];
                    if(get(nxt)) loss=false;
                }
            }
            loses[index(x,y,z)]=loss;
            ++count;
        }
    }
};
int main(int argc,char** argv) {
    #ifdef NDEBUG
    #error "Run this check with assertions enabled."
    #endif
    int k = argc>1?std::atoi(argv[1]):4;
    int xmax = argc>2?std::atoi(argv[2]):40;
    int cmax = argc>3?std::atoi(argv[3]):16;
    if(k<2 || k>100 || k%2 || xmax<2 || xmax>240 || cmax<1 || cmax>200) return 2;
    int bmax=k*xmax, zmax=2*bmax*cmax;
    if(size_t(xmax+1)*(bmax+1)*(zmax+1)>200000000) return 2;
    Table thin(xmax,bmax,zmax,false), unit(xmax,bmax,zmax,true);
    int tested=0, full=0, above=0, bad=0;
    for(int x=2;x<=xmax;x+=2) for(int c=1;c<=cmax;++c){
        const Triple v{x,k*x,2*k*c*x};
        bool success=false;
        for(int mask=1;mask<=15;++mask){
            Triple sample{};
            for(int i=0;i<3;++i) if((mask>>i)&1) sample[i]=v[i];
            bool p=((mask&8)?unit:thin).get(sample);
            ++tested;
            if(mask<15) assert(p);
            else success=p;
        }
        ++full;
        if(k==4 && x>=8*c-2){
            ++above;
            assert(success);
        }
        if(!success && ++bad<=8) std::printf("Failure x=%d c=%d\n",x,c);
    }
    std::printf("k=%d x=2,4,...,%d c=1,...,%d\n",k,2*(xmax/2),cmax);
    std::printf("States including empty slots: %llu\n",
        static_cast<unsigned long long>(thin.count+unit.count));
    std::printf("Subsets: %d  Sets: %d  Full failures: %d\n",tested,full,bad);
    if(k==4) {
        int all=0, analytic=0, extension=0, wrong=0, within=0, completeSets=0;
        for(int x=2;x<=xmax;x+=2) {
            for (int ratio : {3,4}) for (int s=7;s<=8*cmax;++s) {
                ++all;
                const bool reduced=thin.get(Triple{1,ratio,s});
                const bool answer=unit.get(Triple{x,ratio*x,s*x});
                const bool rule=ratio==3 ? s%2==1 : (s%8==0 || s%8==2);
                if (s<=x+2) ++analytic;
                if (s>x+2 && 24*s<=x*x) ++extension;
                if (s<=x+2 || 24*s<=x*x) {
                    ++within;
                    if (ratio==4 && s%8==0) ++completeSets;
                    assert(reduced==answer && rule==answer);
                }
                if (reduced!=answer || rule!=answer) {
                    if (++wrong<=8) std::printf("Discrepancy x=%d ratio=%d s=%d\n",x,ratio,s);
                }
            }
        }
        std::printf("Full sets in linear range: %d  In union: %d\n",above,completeSets);
        std::printf("Full positions for k=3,4 at 7<=s<=%d: %d  Linear: %d  Extra: %d  Union: %d\n",
                    8*cmax,all,analytic,extension,within);
        std::printf("Outside the theorem: %d  Discrepancies in total: %d\n", all-within,wrong);
    }
    if(k==6){
        int tested5=0, misses5=0;
        for(int x=2;x<=xmax;x+=2){
            for(int s=11;s<=12*cmax;++s){
                ++tested5;
                bool expected=(s%2==1);
                if(thin.get({1,5,s})!=expected || unit.get({x,5*x,s*x})!=expected) {
                    if(++misses5<=4) std::printf("Row 5 exception x=%d s=%d\n",x,s);
                }
            }
        }
        std::printf("Row 5 for 11<=s<=%d: %d  Discrepancies: %d\n",12*cmax,tested5,misses5);
        std::printf("Exploratory counts only. Small scales need not meet the theorem.\n");
    }
}
