// Standalone C++17 cross-check for the three dilations and the original.
// Piles keep their labels during play. Zero denotes a removed pile.
// The first table plays all four coordinates directly. The second walks
// a fixed residue and retains all three labels, without any sorting.
#include <array>
#include <cstddef>
#include <iostream>
#include <stdexcept>
#include <vector>

using Core = std::array<int,3>;
using Piles = std::array<int,4>;
using Byte = unsigned char;

struct Rows {
    int w1, w2, width;
    std::vector<Byte> data;
    Rows(int scale, int n) :
        w1(4*scale+1), w2(24*scale+1), width(n+1),
        data(std::size_t(3*scale+1)*w1*w2*width) {}
    Byte* operator()(Core c) {
        return data.data()+((c[0]*w1+c[1])*w2+c[2])*std::size_t(width);
    }
};

void demand(bool ok) {
    if(!ok) throw std::runtime_error("unexpected outcome");
}

Rows prefix(int d) {
    Rows a(d,24*d);
    for (int i=0;i<=3*d;++i)
    for (int j=0;j<=4*d;++j)
    for (int k=0;k<=24*d;++k)
    for (int m=0;m<=24*d;++m) {
        Piles p{i,j,k,m};
        bool lose=true;
        for(int u=0;u<4 && lose;++u) if(p[u])
        for(int v=0;v<4 && lose;++v) if(u!=v && p[v] && p[v]<=p[u]){
            Piles t=p;
            t[u]-=p[v];
            if(a({t[0],t[1],t[2]})[t[3]])lose=false;
        }
        a({i,j,k})[m]=lose;
    }
    return a;
}

bool predicted(int d,int n){
    return (n%d==0 && (n/d)%48==0 && n/d<=3360) ||
           (d==4 && n%1152==3);
}

void check(int d){
    auto start=prefix(d);
    int cases=0,on=0,off=0;
    for(int r=0;r<d;++r){
        int last=(d==4 && r==3)?135379:4000;
        Rows a(1,last);
        for(int i=0;i<=3;++i)
        for(int j=0;j<=4;++j)
        for(int k=0;k<=24;++k){
            Core c{i,j,k};
            auto x=a(c);
            std::vector<Byte*> internal;
            for(int u=0;u<3;++u) if(c[u])
            for(int v=0;v<3;++v) if(u!=v && c[v] && c[v]<=c[u]){
                auto t=c;
                t[u]-=c[v];
                internal.push_back(a(t));
            }
            for(int t=0;t<=last;++t){
                if(t*d+r<=24*d){
                    x[t]=start({d*i,d*j,d*k})[t*d+r];
                    continue;
                }
                bool loss=true;
                for(auto y:internal) if(y[t]) {loss=false;break;}
                for(auto u:c) if(u && x[t-u]) {loss=false;break;}
                x[t]=loss;
            }
        }
        for(int t=0;t<=last;++t){
            int n=t*d+r;
            if(n==0 || n==3*d || n==4*d || n==24*d)continue;
            bool loss=true;
            for(int mask=0;mask<8;++mask){
                Core c{(mask&1)?3:0,(mask&2)?4:0,(mask&4)?24:0};
                if(!a(c)[t])loss=false;
            }
            demand(loss==predicted(d,n));
            ++cases;
            if(loss)(r==0?on:off)++;
        }
    }
    std::cout << "scale " << d << " cases " << cases << " on " << on << " off " << off << '\n';
}

int main(){
    for(int d=1;d<=4;++d)check(d);
}
