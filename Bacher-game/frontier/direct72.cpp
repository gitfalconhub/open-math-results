// A labelled-pile check of every finite input needed for the 72 result.
// Each move decreases one coordinate. Zero represents a removed pile.
// No period or classification is used to compute the game outcomes.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Pos = std::array<int,4>;
constexpr int limit = 2666 + 144 - 1;
static std::uint8_t table[2][3][241][limit+1];
static auto &at(const Pos& x){ return table[x[0]][x[1]][x[2]][x[3]]; }
static bool adjudicate(Pos x) {
    bool p = true;
    for(int i=0; i<4; ++i) for(int j=0; j<4; ++j) {
        if(i==j || !x[j] || x[i]<x[j]) continue;
        Pos y=x;
        y[i]-=x[j];
        if(at(y)==0) throw std::runtime_error("uncomputed child");
        if(at(y)==1) p = false;
    }
    return p;
}
static bool good(int a,int b) {
    bool ok=true;
    for(int m=1;m<16;++m) {
        Pos x={m&1, m&2, (m&4)?a:0,(m&8)?b:0};
        if(!at(x)) throw std::runtime_error("missing subset");
        ok &= at(x)==1;
    }
    return ok;
}
static bool listed(int b) {
    switch (b) {
        case 96: case 120: case 176: case 240: case 260: case 264: return true;
        case 100: case 200: case 244: return false;
    }
    switch(b%144) {
        case 4: case 12: case 16: case 56: case 68: case 100: return true;
        default: return false;
    }
}
int main(){
    int states=0;
    for(int i=0;i<=1;++i) for(int j=0;j<=2;++j)
    for(int a=0;a<=72;++a) for(int b=0;b<=limit;++b) {
        if(i+j+a+b==0) continue;
        Pos x{i,j,a,b};
        at(x)=adjudicate(x)?1:2;
        ++states;
    }
    int extra=0;
    for(int i=0;i<=1;++i) for(int j=0;j<=2;++j)
    for(int a=73;a<=240;++a) for(int b=0;b<=264;++b) {
        Pos x{i,j,a,b};
        at(x)=adjudicate(x)?1:2;
        ++extra;
    }
    int combined=0;
    for(int a:{96,120,240,264}) for(int b:{96,120,240,264}) if(a<b) {
        if(at({1,2,a,b})!=2) throw std::runtime_error("joint position");
        ++combined;
    }
    if(combined!=6 || at({0,0,120,240})!=1)
        throw std::runtime_error("cross-check");
    std::cout << "extra positions " << extra << ", incompatible combinations " << combined << "\n";
    int tested=0,accepted=0;
    for(int p=1;p<=18;++p) for(int k=1;k<=p+1;++k){
        int a=4*p,b=2*a*k;
        if (good(a,b)!=(p<18)) throw std::runtime_error("aligned case");
        ++tested;
    }
    std::vector<int> hits;
    for(int b=73;b<=limit;++b) {
        const bool ok=good(72,b);
        if(ok!=listed(b)) throw std::runtime_error("classification");
        accepted+=ok;
        if (ok && b<=264) hits.push_back(b);
    }
    std::cout << "labelled nonempty positions " << states << "\naligned cases " << tested;
    std::cout << "\nall additions 73.." << limit << " = " << limit-72 << " checked, " << accepted << " accepted";
    std::cout << "\nhits through 264";
    for(int x:hits) std::cout << " " << x;
    std::cout << "\n";
}
