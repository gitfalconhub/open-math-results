// Test upstream propagation and variable-time bounds on actual legal moves.
// The move table and sample convention are from key_check.cpp.
// c++ -std=c++17 -O3 path_check.cpp -o path_check && ./path_check 256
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
    using std::min; using std::max; using std::vector;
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
            const int V=count(T);

            struct Cell {
                bool one=false,zero=false,d=false,u=false;
                bool west=false,east=false,link=false,h=false;
                int fee=0,down=0,up=0,df=0;
            };
            vector<vector<Cell>> G(T+1,vector<Cell>(k));
            for(int r=1;r<k;++r) {
                Cell& cell=G[1][r];
                cell.one=cell.d=!N(2*i+2*r);
                cell.zero=cell.u=true;
                assert(!W(1,r)||cell.one);
            }
            auto door=[&](int y){return !N(y-1)&&(!Z(y-3)||Z(y-2));};
            int refund=0;
            for(int j=1;j<T;++j) {
                auto &p=G[j],&c=G[j+1];
                c[0].one=c[0].zero=true;
                for(int r=1;r<k;++r){
                    const int y=(2*j+1)*i+2*r,x=y+i;
                    bool act=N(y)||!Z(y-1)||door(y);
                    c[r].one=!N(x)&&(c[r-1].one||N(x-1)||door(y))&&(p[r].one||act);
                    c[r].zero=N(x)||(!N(y)&&(Z(y-1)||!Z(y-2))&&p[r].zero)||
                              (!N(x-1)&&c[r-1].zero);
                    assert(W(j+1,r)?c[r].one:c[r].zero);
                }
                for(int r=k-1;r>=1;--r){
                    const int y=(2*j+1)*i+2*r,x=y+i;
                    bool trap=Z(y-1)&&Z(y)&&Z(y+1)&&!N(y-1)&&!N(y)&&!N(y+1)&&
                              (!Z(y-3)||Z(y-2))&&(N(x)||N(x-2))&&!N(x+2);
                    p[r].link=r+1<k&&(trap||(N(x)&&Z(y-1)&&p[r+1].link));
                    p[r].west=!N(x-1);
                    p[r].east=!Z(y-1)&&!N(x);
                    bool path=(N(x)||N(x-2))&&p[r].link;
                    p[r].h=!W(j,r)&&Z(y-1)&&(W(j+1,r)||path);
                    p[r].df=p[r].zero&&Z(y-1)&&(c[r].one||path);
                    p[r].down=p[r].west&&c[r].zero&&(p[r].one||(Z(y-1)&&path));
                    p[r].up=p[r].east&&p[r].zero&&c[r].one;
                    int flow=int(p[r].h)+W(j,r)-W(j+1,r);
                    assert(flow<=p[r].down&&-flow<=p[r].up&&p[r].h<=p[r].df);
                    if(r==k-1)continue;
                    bool born=!N(x)&&N(x+2), other=!Z(y-1)&&Z(y+1);
                    p[r].fee=int(born||other)+int(born&&other&&p[r+1].link);
                    refund+=int(born&&other&&!p[r+1].link);
                    assert(drop(j+1,r)+p[r+1].h<=drop(j,r)+p[r].h+p[r].fee);
                    bool act=N(y)||!Z(y-1)||door(y);
                    bool first=N(x+2)||(!N(y+2)&&(!Z(y)||(Z(y+1)&&!N(y-i+1))));
                    bool stay=N(x+2)||(!N(y+2)&&!Z(y));
                    bool inherited=p[r].one&&((p[r].d&&stay)||(N(x+2)&&p[r+1].one));
                    bool fresh=p[r].zero&&act&&(N(x+2)||p[r+1].zero);
                    c[r].d=c[r].one&&c[r+1].zero&&first&&(inherited||fresh);
                    c[r].u=c[r].zero&&c[r+1].one&&(N(x+1)||door(y+2))&&
                        (p[r+1].one||!Z(y+1)||door(y+2))&&(!N(x-1)||!Z(y+1)||p[r].u);
                    assert(!drop(j+1,r)||c[r].d);
                    assert(W(j+1,r)||!W(j+1,r+1)||c[r].u);
                }
            }
            int low=G[T][1].zero, high=G[T][1].one;
            for(int r=1;r+1<k;++r){
                const auto &p=G[T];
                int zero=p[r+1].zero?max(low,p[r].d&&high?high+1:0):0;
                int one=p[r+1].one?max(high,p[r].u&&low?low+1:0):0;
                low=zero; high=one;
            }
            const int score=max(low,high)-1;
            assert(V<=score);
            int offers=0,conflicts=0,tip=0;
            for(int r=1;r+1<k;++r){
                const auto& s=G[T][r];
                if(!s.d&&!s.u)continue;
                ++offers;
                if(s.d&&s.u)tip=-tip;
                else {
                    int z=s.u?1:-1;
                    conflicts+=(z==tip);
                    tip=z;
                }
            }
            assert(V+conflicts<=offers);

            auto schedule=[&](bool rises,int t,bool simple) {
                vector<int> now(T+1),was(T+1),cand(T+1),tar(T+1),old(T+1);
                auto lo=[&](int j,int r){
                    const auto& s=G[j][r];
                    return simple?int(s.west):(rises?s.down:s.df);
                };
                auto hi=[&](int j,int r){
                    const auto& s=G[j][r];
                    return simple?int(s.east):(rises?s.up:0);
                };
                for(int j=T-1;j>=1;--j) now[j]=now[j+1]+lo(j,1);
                for(int r=1;r+1<k;++r){
                    tar[T]=0;
                    for(int j=T-1;j>=1;--j)tar[j]=tar[j+1]+G[j][r].fee;
                    for(int j=1;j<=T;++j){
                        bool yes=rises?(!W(j,r)&&W(j,r+1)):drop(j,r);
                        bool b=rises?G[j][r].u:G[j][r].d;
                        if(simple) {
                            int y=(2*j-1)*i+2*r,x=y+i;
                            b=(j==1)||(!N(x+2)&&(!N(x-1)||Z(y-1)||!Z(y-2)));
                        }
                        assert(!yes||b);
                        cand[j]=now[j]+int(j<=t?yes:b)+tar[j];
                        if(r>1) cand[j]=min(cand[j],was[j]+1+old[j]+tar[j]);
                    }
                    vector<int> check;
                    if(k<=128)check=cand;
                    for(int j=2;j<=T;++j) cand[j]=min(cand[j],cand[j-1]+hi(j-1,r+1));
                    for(int j=T-1;j>=1;--j)cand[j]=min(cand[j],cand[j+1]+lo(j,r+1));
                    // Enumerate all possible incoming heights on small rows.
                    if(k<=128)for(int t0=1;t0<=T;++t0){
                        int best=check[t0],cost=0;
                        for(int j=t0-1;j>0;--j){
                            cost+=hi(j,r+1);
                            best=min(best,check[j]+cost);
                        }
                        cost=0;
                        for(int j=t0+1;j<=T;++j){
                            cost+=lo(j-1,r+1);
                            best=min(best,check[j]+cost);
                        }
                        assert(best==cand[t0]);
                    }
                    now.swap(was);cand.swap(now);tar.swap(old);
                }
                const auto& u=G[T];
                int delta=rises?int(u[1].one)+int(u[k-1].zero):int(u[1].zero)+int(u[k-1].one);
                const int result=2*now[T]+(simple?1:delta-1);
                assert(V<=result);
                return result;
            };
            int one=schedule(true,0,false),two=schedule(false,0,false);
            int mid=max(1,k/7),late=max(1,k/8);
            int raw=schedule(true,mid,true),early=schedule(true,late,true);
            int mix=min(schedule(true,late,false),schedule(false,late,false));
            std::printf("%d %d %d %d %d %d %d %d %d %d %d\n",k,V,score,one,two,raw,early,mix,refund,offers,conflicts);
        }
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
