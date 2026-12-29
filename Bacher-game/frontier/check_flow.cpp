// Check the signed variation inequality directly from legal game moves.
// The triangle, period and move loops are from fast_check.cpp in this directory.
// Build with c++ -O3 -std=c++17. Use a maximum k from 5 to 1800.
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


// Fixed terminal time, all possible earlier readings. Edge e starts at a+e.
void check(int k, const Table &tab, int a, int n, int T) {
    const int i = 2*k, wide = n+T+2;
    assert(k>=5 && 1<=a && a+n<k && 1<=T && T<=(k+2)/3+1);
    auto y = [&](int j,int e){ return (2*j)*i+2*(a+e); };
    auto Q = [&](int j,int e){ return bool(tab.cur.at(2*y(j,e))); };
    auto B = [&](int j,int e){ return bool(tab.old.at(2*y(j,e))); };
    auto Z = [&](int z){ return bool(tab.old.at(2*z+1) || tab.prev.at(2*z+1)); };
    auto R = [&](int j,int e){ return !B(j,e) && B(j,e+1); };
    auto real = [&](int j,int e){ return e<n && Q(j,e) && !Q(j,e+1); };
    Row trail(wide), prev(wide);
    int target=0,variation=0,olds=0;
    for(int e=0;e<n;++e) {
        target+=real(T,e);
        variation+=Q(T,e)!=Q(T,e+1);
        trail[e]=real(T,e) && R(T,e);
    }
    assert(variation+Q(T,0)==2*target+Q(T,n));
    int starts=0,spent=0,retired=0,adds=0,projected=0,plain=0;
    int signedOnly=0,early=0,earlySeed=0,earlyCost=0,earlyV=0,earlyDis=0;
    int every=0,active=0,cross=0,merge=0,effective=0;
    int same=0,pass=0;
    int first7=0,prev7=0,miss7=0,early7=0;
    for(int s=T;s>=1;--s) {
        const int N=n+(T-s);
        int raw=0,mass=0,dis=0;
        for(int e=0;e<N;++e) {
            bool drop=real(s,e);
            assert(!trail[e] || R(s,e));
            raw+=drop || R(s,e);
            mass+=drop || trail[e];
            if(e<n)dis+=Q(s,e)!=Q(s,e+1);
        }
        assert(target+retired==mass+adds);
        assert(adds<=spent && spent<=starts+projected);
        assert(variation+Q(T,0)+2*retired<=2*(raw+starts+projected)+Q(T,n));
        assert(variation+Q(s,0)<=2*(raw+projected)+T-s+1);
        assert(variation<=2*(raw+olds+projected)+1);
        assert(adds<=olds+projected);
        if(s==(k+6)/7) {
            first7=raw;prev7=olds+projected;early7=dis;
            for(int e=0;e<=n;++e)miss7+=Q(s,e)!=Q(T,e);
        }
        if(3*(2*(raw+olds+projected)+1)<n) {
            early=s;earlySeed=raw;earlyCost=olds+projected;
            earlyV=dis;earlyDis=0;
            for(int e=0;e<=n;++e)earlyDis+=Q(s,e)!=Q(T,e);
            ++pass;
        }
        if(3*(2*(mass+adds)+1)<n)signedOnly=s;
        if(s==1)break;
        int t=s-1;
        const int x=y(s,0)-i;
        bool guard=Z(x-1) && (tab.old.at(2*x) || !Z(x-3) || Z(x-2));
        olds+=guard;
        starts+=Q(s,0) && !Q(t,0);
        spent+=Q(s,0) && !Q(t,0);
        auto P = [&](int e){
            return e<n && Q(s,e) && !Q(t,e+1) && Z(x+2*e-1);
        };
        int newRaw=0,newFiltered=0;
        for(int e=0;e<=N;++e) {
            prev[e]=R(t,e) && (real(t,e) || (e>0 && trail[e-1]));
            if(e==N)continue;
            bool cur=real(s,e) || trail[e];
            int z=x+2*e;
            bool z0=Z(z-1),z1=Z(z+1);
            bool pulse=e<n && ((!z0 && z1) ||
                (z0 && Z(z) && z1 && (B(s,e) || B(s,e-1))));
            if(e<n && z0 && Z(z) && z1 && (B(s,e) || B(s,e-1)))++cross;
            if(e<n && R(s,e))++plain;
            if(e<n && R(s,e) && R(t,e+1))++same;
            if(e<n && R(s,e) && real(s,e))++merge;
            bool activeStart=trail[e] && !R(t,e+1);
            bool fresh=R(s,e) && !R(t,e+1);
            bool fp=pulse || activeStart;
            newRaw+=pulse || fresh;
            newFiltered+=fp;
            ++every;
            active+=trail[e];
            assert(!cur || !P(e+1));
            assert((!trail[e] || !Q(s,e+1)) && (!fresh || R(s,e)));
            if(e<n && real(s,e) && !trail[e] && !pulse) {
                assert(!Q(t,e+1) && z0);
            }
            if(e+1<n && !pulse && z1) {
                assert(z0);
                if(!Q(s,e) && Q(s,e+1))assert(Q(t,e+1));
            }
        }
        assert(!P(N));
        for(int e=-1;e<N;e++) {
            int used=(e<0?0:int(real(s,e)||trail[e]))+P(e+1);
            int cap=(e<0?0:int(P(e)))+int(real(t,e+1)||prev[e+1]);
            assert(0<=used && used<=1);
            if(used>cap) {
                ++adds;
                if(e<0)assert(guard && !Q(t,0) && Q(s,0));
                else {
                    ++effective;
                    int z=x+2*e;
                    bool pulse=e<n && ((!Z(z-1) && Z(z+1)) ||
                        (Z(z-1) && Z(z) && Z(z+1) && (B(s,e) || B(s,e-1))));
                    assert(pulse || (trail[e] && !prev[e+1]));
                }
            } else retired+=cap-used;
        }
        projected+=newRaw;spent+=newFiltered;
        trail.swap(prev);
    }
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        k,a,n,T,variation,early,earlySeed,earlyCost,earlyV,earlyDis,pass,signedOnly,
        every,active,cross,merge,effective,plain,same,starts,olds,projected,spent,adds,retired,first7,prev7,miss7,early7);
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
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
        if(a%4==0 && a>=20) {
            int k=a/4,T=(k+2)/3+1;
            check(k,seed,1,k-2,T);
            if(k<=30) {
                for(int l=1;l<k;l++)for(int r=l;r<k;r++)for(int u=1;u<=T;u++) {
                    if(l>1 || r<k-1 || u<T)check(k,seed,l,r-l,u);
                }
            } else {
                check(k,seed,k/3,k/3,T);
                check(k,seed,k-T,T-1,T);
            }
        }
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
