// Independent direct game computation for the seed 1,4,24. C++17.
// Zero pads a vacant slot. Equality deletes one occurrence by making it zero.
// No data, table entries or recurrence optimizations are read from the Lean project.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using State = std::array<int,5>;
static void check(bool b) {
    if (!b) throw std::runtime_error("verification failed");
}

struct Game {
    State cap;
    std::vector<uint8_t> data;
    int count = 0;
    size_t index(const State& s) const {
        size_t r=0;
        for (int i=0;i<5;++i) {
            check(s[i]>=0 && s[i]<=cap[i]);
            r=r*(cap[i]+1)+s[i];
        }
        return r;
    }
    bool losing(State s) const {
        std::sort(s.begin(),s.end());
        auto bit=data.at(index(s));
        check(bit<=1);
        return bit;
    }
    void play(State s) {
        bool p=true;
        for (int i=0;i<5;i++) if (s[i]) {
            for (int j=i+1;j<5;j++) {
                State child=s;
                child[j]-=child[i];
                if (losing(child)) p=false;
            }
        }
        data.at(index(s))=p;
        count++;
    }
    explicit Game(State limit) : cap(limit),data(index(cap)+1,2) {
        for (int i=0;i<=cap[0];i++)
        for (int j=i;j<=cap[1];j++)
        for (int k=j;k<=cap[2];k++)
        for (int l=k;l<=cap[3];l++)
        for (int m=std::max(1,l);m<=cap[4];m++)
            play({i,j,k,l,m});
    }
    int witness(State s) const {
        for (int mask=1;mask<32;mask++) {
            State t=s;
            bool used=false;
            for (int i=0;i<5;i++) {
                if (!(mask & (1<<i))) t[i]=0;
                if (t[i]) used=true;
            }
            if (used && !losing(t)) return mask;
        }
        return 0;
    }
};

void all_additions() {
    constexpr int T=554, K=110880;
    Game g({0,1,4,24,T+K+23});
    int rows=0;
    for (int i=0;i<=1;i++)
    for (int j=i;j<=4;j++)
    for (int k=j;k<=24;k++) {
        // All cores with a 1; also the empty core, single piles 4 and 24,
        // and the pairs 4,4m for 1 <= m <= 6. Closed under internal moves.
        if (!(i==1 || j==1 || (j==0 && (k==0 || k==1 || k==4 || k==24))
            || (j==4 && k%4==0))) continue;
        rows++;
        for (int n=T;n<T+24;n++)
            check(g.losing({0,i,j,k,n})==g.losing({0,i,j,k,n+K}));
    }
    int passed=0;
    for (int n=1;n<T+K;n++) {
        if (n==1 || n==4 || n==24) continue;
        bool ok=!g.witness({0,1,4,24,n});
        check(ok==(n%96==2 || n%48==32 || (n<=528 && (n%48==0 || n%48==40))));
        passed+=ok;
    }
    std::cout<<g.count<<" positions, "<<rows<<" repeated 24-entry windows, "
             <<passed<<" passing additions in [1,"<<T+K-1<<"]\n";
}
void graph() {
    Game g({1,4,24,480,528});
    for (int i=1;i<=11;i++) check(!g.witness({0,1,4,24,48*i}));
    int edges=0, tested=0;
    bool link[12][12]={};
    for (int i=1;i<=10;i++)
    for (int j=i+1;j<=11;j++) {
        int bad=g.witness({1,4,24,48*i,48*j});
        bool ok=!bad;
        tested++;
        check(ok==((i==1 && (j==2 || j==6)) || (i==2 && j==5) || (i==4 && j==11)));
        if (ok) {
            link[i][j]=true;
            edges++;
            std::cout<<"pair "<<48*i<<", "<<48*j<<"\n";
        }
    }
    for (int i=1;i<=11;i++)
    for (int j=i+1;j<=11;j++)
    for (int k=j+1;k<=11;k++) check(!(link[i][j] && link[i][k] && link[j][k]));
    std::cout<<g.count<<" positions, "<<tested<<" pairs, "<<edges<<" edges, 0 triangles\n";
}
int main() {
    all_additions();
    graph();
}
