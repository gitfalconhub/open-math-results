// Check the signed variation identity against the legal moves, without using
// algebraic row recurrences to generate any of the entries.
// Table and move loops are adapted from check_open.cpp in this directory.
#include <array>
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



static constexpr int depth=1;
using Rows=std::array<Row,depth+1>;

// r is the paired row. The previous odd third heap is tab.prev.
void check(int r,const Table& tab,const Rows& rows){
    int k=(r+1)/2,T=(k+2)/3+1;
    auto A=[&](int t){return tab.at(2*r,2*t)!=0;};
    auto B=[&](int t){return rows[0].at(2*t)!=0;};
    auto H=[&](int t){return rows[1].at(2*t+1)!=0;};
    auto G=[&](int t){return t/r%2 && !rows[0].at(2*t+1) && !tab.prev.at(2*t+1);};
    auto U=[&](int t){return A(t-r-1);};
    auto P=[&](int t){return B(t+r-2);};
    auto K=[&](int t){return A(t)&&!A(t-2)&&!P(t);};
    auto L=[&](int t){return A(t-3)&&!A(t-1)&&P(t);};
    auto D=[&](int t){return B(t)&&!P(t)&&U(t)&&U(t+2);};
    auto mass=[&](int x){
        int a=0;
        for(int j=0;j<=r;j++)
            a+=K(x+j)+(j>=2&&L(x+j))+(j+2>r&&D(x+j));
        return a;
    };
    auto can=[&](int t){return !B(t)&&(!G(t-1)||G(t-2));};
    auto pair=[&](int t){return can(t)&&can(t+2)&&!G(t+1);};
    auto test=[&](int t,bool fine){
        if(P(t))return !B(t-3)&&G(t-2)&&(!fine||can(t-3));
        if(B(t)){
            if(!B(t-2)&&!B(t-r-1)&&!B(t-r+1))
                return !fine||pair(t-r-1);
            return B(t-2)&&P(t-2)&&(!fine||pair(t-r-1));
        }
        if(fine&&!can(t))return false;
        if(B(t-1)&&!B(t-3))return true;
        if(B(t-2)&&P(t-2)&&(!fine||pair(t-r-3)))return true;
        if(!B(t-1)&&G(t-2)&&(!fine||B(t-2)||can(t-3)||can(t-r-2)))return true;
        return !B(t-2)&&G(t-3)&&(!fine||(!G(t-1)&&(B(t-1)||can(t-r-1))));
    };
    const int end=2*r*T+3;
    const int loc=(2*((k+6)/7)+1)*r-1;
    const int lo=(r<=300?r+5:loc);
    int v=mass(end),early=mass(loc),shorter=0,full=0;
    if(r%2==0&&k>=5){
        for(int i=0;i<k;i++){
            int j=end-1+2*i;
            full+=A(j)!=A(j+2);
            if(i<k-2)shorter+=A(j)!=A(j+2);
        }
        assert(v==full);
    }
    Row usedB(end+2*r+4-lo),usedH(usedB.size());
    int add=0,lost=0,screen=0,coarse=0;
    int all=0,used=0,dups=0,numB=0,numH=0,twice=0;
    int running=v;
    for(int x=end-1;x>=lo;x--){
        int t=x+r+1;
        int a=K(t)+L(t)+D(t),b=K(x)+L(x+2)+D(t-2);
        bool fee=test(t,true),relaxed=test(t,false);
        assert(a<=1&&b<=1&&a<=b+fee&&fee<=relaxed);
        int up=-1,mix=-1;
        if(!P(t)){
            if(B(t)&&!B(t-2)&&!B(t-r-1)&&!B(t-r+1))up=t;
            if(!B(t)&&B(t-1)&&!B(t-3))up=t-1;
            if(B(t-2)&&P(t-2))up=t+r-2;
            if(!B(t)&&!B(t-1)&&H(t-2)&&!H(t))mix=t;
            if(!B(t)&&!B(t-2)&&H(t-3)&&!H(t-1))mix=t-1;
        }else if(!B(t-3)&&H(t-2)&&!H(t-4))mix=t-2;
        if(a>b){
            assert(up>=0||mix>=0);
            if(up>=0){
                assert(B(up)!=B(up-2));
                assert(up==t+r-2||(up==t&&U(t+2))||(up==t-1&&A(t)));
                assert(!usedB.at(up-lo));
                usedB[up-lo]=1;
                ++numB;
            }else{
                assert(H(mix)!=H(mix-2));
                assert(mix==t-2||A(t));
                assert(!usedH.at(mix-lo));
                usedH[mix-lo]=1;
                ++numH;
            }
            ++all;
        }
        twice+=b>=2;
        used+=std::max(b-a,0);
        if(x>=loc){
            add+=a>b;
            lost+=std::max(b-a,0);
            screen+=fee;
            coarse+=relaxed;
        }
        running+=b-a;
        if(x==loc)assert(running==early);
        if(x<=loc+2&&x>=loc-2)assert(running==mass(x));
        // The unsigned H bit at one location can have both a rise and a fall.
    }
    for(size_t i=2;i<usedH.size();++i)
        dups+=usedH[i]&&usedH[i-2]&&H(lo+int(i)-2);
    assert(running==mass(lo)&&early+add==v+lost&&all==numB+numH);
    assert(v+used==running+all);
    // A second test on even paired rows, starting without any
    // observation from the target row. The previous row fixes dest.
    int covered=0,directions=0,limit=0,near=0;
    if(r%2==0&&k>=5){
        const int cut=r+5,final=end+r+1;
        Row live(final+r+2);
        for(int t=cut;t<final;t++){
            const bool ok=t<2*r+4||(P(t)?can(t-3):B(t)?pair(t-r-1):can(t));
            const bool init=t<cut+r+1;
            const int to=P(t)?t+r-1:B(t)?t+2:t+r+1;
            const bool old=((live[t]&1)||init||test(t,true))&&ok;
            const bool early=t<loc?false:t<loc+r+1?(K(t)||L(t)||D(t)):
                ((live[t]&2)||test(t,true))&&ok;
            // Flags are kept independently. Only flag 2 sees the early reading.
            if(K(t)||L(t)||D(t)){
                assert(old&&(t<loc||early));
                assert(to==(K(t)?t+r+1:L(t)?t+r-1:t+2));
                if(L(t)&&(K(to)||L(to)||D(to)))assert(K(to));
                if(D(t))assert(!L(to));
            }
            live[t]=(old?1:0)+(early?2:0);
            live[to]|=live[t];
        }
        int scores[4]={};
        int dp0=0,dp1=0;
        for(int j=0;j<k-2;j++){
            int c=end-1+2*j;
            bool up=live[c+2]&1,down=live[c+3]&1;
            assert(!(!A(c)&&A(c+2))||(live[c+2]&3)==3);
            assert(!(A(c)&&!A(c+2))||(live[c+3]&3)==3);
            covered+=up||down;
            directions+=up+down;
            for(int b=0;b<4;b++){
                bool value=((scores[b]^b)&1)!=0;
                if((live[c+(value?3:2)]>>(b/2))&1)++scores[b];
            }
            int z=std::max(dp0,down?dp1+1:0),o=std::max(dp1,up?dp0+1:0);
            dp0=z;dp1=o;
        }
        limit=std::max(scores[0],scores[1]);
        near=std::max(scores[2],scores[3]);
        assert(std::max(dp0,dp1)==limit);
        assert(shorter<=near&&near<=limit&&limit<=covered&&covered<=k-2);
    }
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        r,shorter,v,early,add,lost,screen,coarse,end-lo,all,used,numB,numH,twice,dups,
        covered,directions,limit,near);
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+40*n+40;
    Rows rows;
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
        if(a%2==0) {
            for(int j=0;j<depth;j++)rows[j].swap(rows[j+1]);
            rows[depth]=seed.cur;
        }
        if(a%2==0 && a>=10)check(a/2,seed,rows);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
