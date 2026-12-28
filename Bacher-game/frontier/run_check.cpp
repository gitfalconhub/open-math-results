// Verify the two-time rule, alternation and run bounds by ordinary legal moves.
// Table and move enumeration adapted from strip_check.cpp in this directory.
// Build with c++ -O3 -std=c++17. Use a maximum k from 5 to 1800.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <array>
#include <string>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <utility>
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




struct Totals {
    long long int pairs=0,turns=0,added=0,removed=0,triples=0,late=0;
    long long int five=0,miss=0,clean=0,signedCount=0;
    long long int alone[6]={},fired[6]={};
};

void check(int k, const Row& g, const Row& north, const Row& e, const Row& d, Totals& c) {
    const int i=2*k,m=i-1,T=2*((k+2)/3+1);
    auto E=[&](int j){return bool(g[2*j]);};
    auto P=[&](int j){return bool(north[2*j]);};
    auto H=[&](int j){return bool(g[2*j+1]);};
    auto D=[&](int j){return bool(d[2*j+1]);};
    auto A=[&](int j){return bool(e[2*j]);};
    for(int t=2;t<T;t+=2){
        int old=0,now=0,inc=0,dec=0,flips=0;
        int from=0,to=0;
        bool zeroLeft=false,oneLeft=false;
        int tailOld=0,tailNew=0;
        for(int r=1;r<k;r++){
            ++c.pairs;
            int x=(t+1)*i+2*r,y=x+i;
            bool f=E(x-i),ans=E(y),left=E(y-2),past=E(x-i-2);
            bool u=P(y),v=P(y-1),p=P(x),w=E(x-1),h=H(x-1);
            assert(!(p && v));
            assert(ans==(!u && (v || left || w) && (p || w || f || h)));
            bool zero=u,one=!u && (w || (v && h));
            assert(ans==(one || (!zero && ((left && (p || h)) || (v && f) || (left && f)))));
            if(r==1)from=f!=ans;
            if(r>1){
                old+=f!=past;now+=ans!=left;
                bool push=past==f && f==left && left!=ans;
                bool erase=past!=f && f==left && left==ans;
                bool turn=(zero && !zeroLeft) || (one && !oneLeft);
                assert(!push || turn);
                inc+=push;dec+=erase;flips+=turn;
                if(t>=2*(k-r)){
                    tailOld+=f!=past;
                    tailNew+=ans!=left;
                }
            }
            to=f!=ans;zeroLeft=zero;oneLeft=one;
            if(r>=3 && E(y-4) && !left && ans){
                ++c.triples;
                if(!P(y-2)){
                    assert(E(x-2) && !past && !w && !p && (f || h));
                    if(!(((x-3)/m)%2)){
                        ++c.late;
                        assert(f || D(x-3) || D(x-1));
                    }
                }
                if(r>=5 && E(y-8) && !E(y-6)){
                    ++c.five;
                    if(!past && f)continue;
                    ++c.miss;
                    bool why[6]={P(y-2),P(y-6),D(x-1),D(x-3),A(x-3),P(x-i-2)};
                    int hits=0;
                    for(int s=0;s<6;++s){
                        c.fired[s]+=why[s];hits+=why[s];
                    }
                    assert(hits);
                    if(hits==1){
                        for(int s=0;s<6;++s)if(why[s]){
                            if(!c.alone[s])std::printf("sole cause %d at k %d t %d r %d\n",s+1,k,t,r);
                            ++c.alone[s];
                        }
                    }
                    if(!why[0] && !why[1] && !why[2] && !why[3] && !why[4]){
                        ++c.clean;
                        assert(h && north[2*(x-3)+1] && P(x-i-2));
                        if(!e[2*(x-1)+1] && ((x-1)/m)%2){
                            ++c.signedCount;
                            assert(!P(x-i));
                        }
                    }
                }
            }
        }
        assert(now+to+2*dec==old+from+2*inc);
        assert(inc<=flips);
        if(k==34 && t==8)assert(tailOld==0 && tailNew==1);
        c.added+=inc;c.removed+=dec;c.turns+=flips;
    }
}

// D rows are saved in a ring, newest first when sampled by back().
using OddRows = std::array<Row,4>;
void certify(int k,const Row& current,const OddRows& hist){
    const int i=2*k,T=(k+2)/3+1;
    auto E=[&](int s,int r){return bool(current[2*(2*i*s+2*r)]);};
    auto back=[&](int h,int x){return bool(hist[(i-h)%4][2*x+1]);};
    std::vector<int> last(k,1),cut(k,1),actual(k,1);
    long long first=0,second=0,act1=0,act2=0;
    for(int r=1;r<k;++r)for(int s=1;s<T;++s){
        int x=i*(2*s+1)+2*r,y=x+i;
        bool old=E(s,r),now=E(s+1,r);
        bool up=!old && now && (r==1 || !E(s+1,r-1));
        bool split=r>1 && E(s+1,r-1) && !now && old && E(s,r+1);
        if(r+s<k){
            bool flag=back(2,x-1) || back(1,x-2) || back(4,x-1) ||
                back(3,x-2) || back(2,x-3) || back(1,x-4) || back(3,x);
            assert(flag || (!up && !split));
            if(flag){last[r]=s+1;++first;}
        }else{
            bool rise=back(3,x-4) || back(2,x-5) || back(3,x-2) || back(2,x-3);
            bool drop=back(3,y-2) || back(2,y-3) || back(2,y-1) || back(4,y-1);
            assert(!up || rise);
            assert(!split || drop);
            if(rise || drop){last[r]=s+1;++second;}
        }
        if(up || split){actual[r]=s+1;act1+=up;act2+=split;}
    }
    auto stretch=[&](std::vector<int> c){
        for(int r=k-2;r>0;--r)c[r]=std::max(c[r],c[r+1]);
        for(int r=2;r<k;++r)c[r]=std::max(c[r],c[r-1]-1);
        return c;
    };
    cut=stretch(last);
    auto strict=stretch(actual);
    int runs=0,final=0,minimum=0,early=0,half=0,halfRuns=0;
    int h3=0,h5=0,l3=0,l5=0;
    const int stop=2*((k-1)/2);
    for(int r=1;r+2<=stop;++r){
        int j=0;
        while(j<5 && r+j<=stop && E(T,r+j)==((r+j)%2==0))++j;
        if(r%2==0){h3+=j>=3;h5+=j>=5;}
        else{l3+=j>=3;l5+=j>=5;}
    }
    for(int r=1;r<k;++r){
        assert(cut[r]>=last[r] && cut[r]<=T && cut[r]>=strict[r]);
        if(r>1)assert(cut[r]<=cut[r-1] && cut[r]+1>=cut[r-1]);
        if(k<=128){
            int target=1;
            for(int u=1;u<k;++u)target=std::max(target,last[u]-std::max(0,r-u));
            assert(cut[r]==target);
        }
        runs+=E(cut[r],r) && (r==1 || !E(cut[r-1],r-1));
        final+=E(T,r) && (r==1 || !E(T,r-1));
        minimum+=E(strict[r],r) && (r==1 || !E(strict[r-1],r-1));
        early+=E(cut[r],r)!=E(T,r);
        half+=E(T/2,r)!=E(T,r);
        halfRuns+=E(T/2,r) && (r==1 || !E(T/2,r-1));
    }
    assert(final<=runs && final<=minimum);
    std::printf("row %d %d %d %d %d %d %d %d %d %lld %lld %lld %lld %d %d %d %d %d %d\n",
        k,T,cut[1],cut[k-1],runs,final,minimum,early,strict[1],first,second,act1,act2,half,halfRuns,h3,h5,l3,l5);
}
int main(int argc,char** argv) {
    const int n=argc==2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+4*n;
    Table unit(A,B), twoOnes(A,B), seed(A,B);
    // At a=0 these are (1,b), (1,1,b) and (1,2,b).
    for (int b=0;b<=B;++b) {
        unit.cur[b]=!(b && unit.cur[b-1]);
        twoOnes.cur[b]=!(unit.cur[b] || (b && twoOnes.cur[b-1]));
        seed.cur[b]=!(twoOnes.cur[b] || (b && seed.cur[b-1])
                           || (b>=2 && seed.cur[b-2]));
    }
    unit.save(0); twoOnes.save(0); seed.save(0);
    Totals c;
    Row prevEven,prevOdd;
    OddRows hist;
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
        if(a%4==0 && a>=20)check(a/4,seed.cur,seed.old,prevEven,prevOdd,c);
        if(a%4==0 && a>=32)certify(a/4,seed.cur,hist);
        if(a%2==1)hist[(a/2)%4]=seed.cur;
        if(a%4==0)prevEven=seed.cur;
        if(a%4==1)prevOdd=seed.cur;
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    std::printf("through %d updates %lld starts %lld created %lld erased %lld\n",n,
        c.pairs,c.turns,c.added,c.removed);
    std::printf("triples %lld right test %lld five %lld changed pair %lld crossing %lld signed %lld\n",
        c.triples,c.late,c.five,c.miss,c.clean,c.signedCount);
    for(int s=0;s<6;++s)
        std::printf("cause %d present %lld sole %lld\n",s+1,c.fired[s],c.alone[s]);
}
