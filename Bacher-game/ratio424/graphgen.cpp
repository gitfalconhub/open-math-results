// Untrusted generator for finite witness rows. The Lean checker verifies
// the equations independently for each number in each finite row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using State = std::array<int,5>;
using Row = std::vector<uint8_t>;
std::vector<Row> table(2*5*25*481);
Row& row(const State& s) {return table.at(((s[0]*5+s[1])*25+s[2])*481+s[3]);}

int main() {
    size_t count=0,rows=0;
    for (int i=0;i<=1;i++)
    for (int j=i;j<=(i?4:1);j++)
    for (int k=j;k<=(j?24:1);k++)
    for (int l=k;l<=((i||k>4)?96:(k?432:480));l++) {
        int lo=std::max(1,l),hi=(i||k>4)?192:528;
        State p={i,j,k,l,0};
        Row& r=row(p);
        r.resize(hi+1,2);
        rows++;
        for (int x=lo;x<=hi;x++) {
            p[4]=x;
            bool value=true;
            for (int u=0;u<5 && value;u++) if (p[u]) for (int v=u+1;v<5;v++) {
                State t=p;
                t[v]-=p[u];
                std::sort(t.begin(),t.end());
                auto q=row(t).at(t[4]);
                if (q==2) throw std::runtime_error("missing child");
                if(q) {value=false;break;}
            }
            r[x]=value;
            count++;
        }
        std::cout<<lo<<" "<<hi+1;
        for (int t=3;t>=0;t--) if (p[t]) std::cout<<" "<<p[t];
        std::cout<<":";
        for (int x=hi;x>=0;x--) std::cout<<(r[x]==1?'1':'0');
        std::cout<<"\n";
    }
    std::cerr<<rows<<" rows, "<<count<<" positions\n";
}
