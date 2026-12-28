// Direct check of the ordinary game for the finite input positions.
// c++ -std=c++17 -O2 seed_check.cpp -o seed_check && ./seed_check
// A 1 is always present. Store all four entries when generating moves.
// Empty entries are placeholders. Delete one of equal positive entries.
// The largest three entries are sufficient to index a position.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using Game = std::array<int,4>;
struct Games {
    int X,Y,Z;
    std::vector<int8_t> table;
    size_t total=0;
    size_t at(int x,int y,int z) const {
        return (size_t(z)*(Y+1)+y)*(X+1)+x;
    }
    bool known(Game v) const {
        std::sort(v.begin(),v.end());
        auto i=std::find(v.begin(),v.end(),1);
        assert(i!=v.end());
        *i=0;
        std::sort(v.begin(),v.end());
        assert(v[0]==0 && v[1]<=X && v[2]<=Y && v[3]<=Z);
        const auto value=table[at(v[1],v[2],v[3])];
        assert(value==0 || value==1);
        return value==1;
    }
    bool loses(const Game &p) const {
        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) {
            if(p[i]==0 || p[j]==0)continue;
            Game q=p;
            if(p[i]<p[j])q[j]-=q[i];
            else q[i]-=q[j];
            if(known(q))return false;
        }
        return true;
    }
    Games(int x,int y,int z) : X(x),Y(y),Z(z),table(size_t(x+1)*(y+1)*(z+1),-1) {
        for(int k=0;k<=Z;k++)
            for(int j=0;j<=std::min(Y,k);j++)
                for(int i=0;i<=std::min(X,j);i++){
                    table[at(i,j,k)]=loses({1,i,j,k});
                    ++total;
                }
    }
};
int main(){
    constexpr int K=24;
    constexpr int X=6*K;
    Games g(X,4*X,7*X);
    int inputs=0;
    for(int k=2;k<=K;k++){
        const int a=2*k,x=3*a;
        for(int y : {a,x}){
            assert(g.known({1,y,3*y,7*y-2}));
            ++inputs;
        }
        if(a%4!=2){
            assert(g.known({1,x,4*x,4*x-2}));
            ++inputs;
        }
    }
    std::printf("%zu states. %d positive tests, counting shared positions once per use. Scales 12 through %d by 6.\n",g.total,inputs,X);
    // Check the rule in the third row and the exact prefix criterion,
    // including scales outside the range of the seed certificate.
    Games t(22,4*22,8*22*96);
    int third=0,prefix=0;
    for(int x=2;x<=22;x+=2){
        for(int s=4;s<=8*96;s++){
            const bool v=t.known({1,x,3*x,s*x});
            if(s%2==0)assert(!v);
            else if(s>=7){
                assert(v!=t.known({1,x,3*x,s*x-1}));
                if(s%12!=5)assert(v);
            } else continue;
            ++third;
        }
        bool all=true;
        for(int c=1;c<=96;c++){
            int top=8*c*x;
            all=all && !t.known({1,x,4*x,top-1});
            assert(t.known({1,x,4*x,top})==all);
            if(c>1)assert(t.known({1,x,4*x,top-4*x})!=t.known({1,x,4*x,top-8*x}));
            ++prefix;
        }
    }
    std::printf("%zu states. %d third-row and %d prefix checks.\n",t.total,third,prefix);
}