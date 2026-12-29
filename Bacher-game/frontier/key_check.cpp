// Check disjoint charges for new 10 edges, and the directed rise bound.
// The legal move table follows gap_check.cpp in this directory.
// c++ -std=c++17 -O3 key_check.cpp -o key_check && ./key_check 256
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

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):256;
    if(n<68 || n>1024) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+4*n+8;
    long long edges=0,strips=0,births=0,tokens=0,discount=0,late=0;
    int lastBad[6]={}, worst[6]={}, netBad[6]={};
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
        if (a % 4 == 0 && a>=20) {
            const int k=a/4, i=2*k, T=(k+2)/3+1;
            auto E=[&](int t) { return bool(seed.cur.at(2*t)); };
            auto N=[&](int t) { return bool(seed.old.at(2*t)); };
            auto H=[&](int t) { return bool(seed.old.at(2*t+1)); };
            auto Z=[&](int t) { return H(t)||bool(seed.prev.at(2*t+1)); };
            auto W=[&](int j,int r){return E(2*j*i+2*r);};
            auto drop=[&](int j,int r){return W(j,r)&&!W(j,r+1);};
            auto count=[&](int j){
                int s=0;
                for(int r=1;r+1<k;++r)s+=W(j,r)!=W(j,r+1);
                return s;
            };
            int V=count(T);
            std::vector<int> seen(k), all;
            int sumFee=0, sumWest=0;
            for(int j=T-1;j>=1;--j) {
                ++strips;
                std::vector<int> toll(k);
                for(int v=0;v+1<k;++v) {
                    const int y=(2*j+1)*i+2*v, x=y+i;
                    const bool pulse=Z(y+1)&&(!Z(y-1)||Z(y));
                    if(N(y)) toll[v]=2*y;
                    else if(!N(x)&&N(x+2)) toll[v]=2*(x+2);
                    else if(pulse){
                        int z=Z(y)?y:y-2;
                        assert(Z(z)&&z+(!Z(z+1)?2:0)==y);
                        toll[v]=2*z+1;
                    }
                    int b=toll[v];
                    if(b){
                        ++tokens;
                        assert((b/2)%2==0);
                        assert(seed.old.at(b)||(b%2==1&&seed.prev.at(b)));
                        all.push_back(b);
                        if(!seen[v])seen[v]=b;
                    }
                }
                int old=0, fresh=0, gone=0, unionSize=0;
                for(int v=0;v+1<k;++v)unionSize+=bool(seen[v]);
                auto credit=[&](int r){
                    int x=(2*j+2)*i+2*r;
                    return (!W(j,r)&&Z(x-i-1)&&(W(j+1,r)||N(x)||N(x-2)))?1:0;
                };
                sumWest+=!N((2*j+2)*i+1);
                int prior=-1;
                for(int r=1;r+1<k;++r) {
                    ++edges;
                    int x=(2*j+2)*i+2*r, y=x-i;
                    int fee=(!N(x)&&N(x+2))+(!Z(y-1)&&Z(y+1));
                    assert(drop(j+1,r)+credit(r+1)<=drop(j,r)+credit(r)+fee);
                    assert(credit(r)+W(j,r)<=W(j+1,r)+!N(x-1));
                    assert(W(j+1,r)<=credit(r)+W(j,r)+!Z(y-1));
                    sumFee+=fee;
                    if(drop(j+1,r)&&!drop(j,r)){
                        ++births;
                        assert(toll[r]||toll[r-1]);
                    }
                    old+=drop(j,r);
                    if(drop(T,r)&&!drop(j,r)) {
                        ++fresh;
                        const int v=seen[r]?r:r-1;
                        assert(seen[v]&&v>prior);
                        prior=v;
                    }
                    gone+=drop(j,r)&&!drop(T,r);
                }
                discount+=gone;
                late+=fresh;
                assert(fresh<=unionSize);
                assert(V+W(T,1)+W(j,k-1)+2*gone==
                       count(j)+W(j,1)+W(T,k-1)+2*fresh);
                const int bound=2*(old+unionSize)+1;
                int net=count(j)+2*(sumFee+sumWest+1);
                assert(V<=net);
                assert(V<=bound);
                for(int h=0;h<6;++h)if(j==std::max(1,k/(h+5))) {
                    if(10*bound>=3*(k-2))lastBad[h]=k;
                    if(10*net>=3*(k-2))netBad[h]=k;
                    if(k>=128)worst[h]=std::max(worst[h],(10000*bound+k-3)/(k-2));
                }
            }
            std::sort(all.begin(),all.end());
            assert(std::adjacent_find(all.begin(),all.end())==all.end());
        }
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    std::printf("k=5..%d strips=%lld edges=%lld births=%lld tokens=%lld new=%lld gone=%lld\n",
        n,strips,edges,births,tokens,late,discount);
    for(int h=0;h<6;++h)
        std::printf("divisor %d last>=30%% %d, ceil(bp) k>=128 %d, net last>=30%% %d\n",
            h+5,lastBad[h],worst[h],netBad[h]);
}
