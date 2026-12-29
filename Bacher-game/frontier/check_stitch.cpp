// Transfer through overlapping intervals of neighboring answers.
// Legal-move reference table and period checks adapted from check_track.cpp.
#include <set>
#include <cstdint>
#include "stitch_diagram.hpp"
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
static long long tiles,states,edges,exact,fixtures,quotients;
struct Pair {
    int lower=0,top=0;
    bool operator<(Pair b) const {
        return lower!=b.lower?lower<b.lower:top<b.top;
    }
};

void check(int r,const Table& tab,const Rows& rows){
    int k=r/2, T=(k+2)/3+1;
    if(k>256 && k%360!=359) return;
    auto A=[&](int t){return tab.at(2*r,2*t)!=0;};
    auto B=[&](int t){return rows[0].at(2*t)!=0;};
    auto Z=[&](int t){return rows[0].at(2*t+1)||tab.prev.at(2*t+1);};
    auto raw=[&](int x,int n){
        int mask=0;
        for(int j=0;j<=2*n;j++)if(A(x+j))mask|=1<<j;
        return mask;
    };
    // One update, starting with either west bit in the closed block.
    // The western predecessor in the open block has one usable bit.
    auto play=[&](int u,int v,int n,bool left,bool sw){
        int y=v+r;
        bool c=left&&!B(v-1);
        bool w=sw&&!B(y-1)&&!c;
        bool gap=!Z(y-2)&&!Z(y-1);
        bool empty=gap?sw:Z(y-1)&&!w;
        bool h=!Z(y-1)&&!w;
        assert(!gap||Z(y));
        Pair ans;
        for(int j=0;j<=2*n;++j){
            c=!B(v+j)&&!c&&!(u>>j&1);
            bool e=!B(y+j)&&empty&&!c;
            h=!Z(y+j)&&!h&&!e;
            empty=!h&&!e;
            if(c)ans.lower|=1<<j;
            if(e)ans.top|=1<<j;
        }
        return ans;
    };
    // Endpoint prices count one plus changes, reserving 0 for unavailable.
    auto upper=[&](int begin,int length,int time,int base,int width){
        assert(begin>0 && begin+length<k && 0<=base && base<time && time<=T);
        int val[2]={1,1}, active=0, missed=0, on=-1;
        for(int a=begin;a<begin+length;a+=width){
            int n=std::min(width,begin+length-a), m=2*n+1;
            ++tiles;
            std::set<int> set;
            for(int u=0;u<(1<<m);++u) if(!(u&(u>>1)))set.insert(u);
            int next[2]={0,0};
            bool up=false,down=false;
            for(int t=base+1;t<=time;++t){
                int v=2*r*t+2*a, y=v+r;
                ++quotients;
                bool gap=!Z(y-2)&&!Z(y-1);
                std::set<int> image;
                assert(set.count(raw(v-r,n)));
                bool found=false;
                for(int u:set){
                    ++states;
                    Pair p[3]={play(u,v,n,0,0),play(u,v,n,1,0),play(u,v,n,gap,1)};
                    Pair q=play(u,v,n,!gap,1);
                    assert(q.lower==p[0].lower||q.lower==p[1].lower);
                    bool same=false;
                    for(auto z:p){
                        if(z.lower==q.lower&&z.top==q.top)same=true;
                        if(u==raw(v-r,n)&&z.lower==raw(v,n)&&z.top==raw(y,n))found=true;
                        assert(!(z.top&(z.top>>1))&&!(z.lower&(z.lower>>1)));
                        image.insert(z.top);
                        if(t==time){
                            int l=z.lower&1, b=z.lower>>(2*n), cost=0;
                            for(int j=0;j<2*n;j+=2)cost+=((z.lower>>j)^(z.lower>>(j+2)))&1;
                            if(val[l])next[b]=std::max(next[b],val[l]+cost);
                            up|=l<b;down|=b<l;
                        }
                    }
                    assert(same);
                }
                assert(found);
                set.swap(image);
            }
            if(up||down) {
                ++active;
                if(up&&down){ if(on>=0)on=1-on; }
                else { missed+=on==int(up); on=up; }
            }
            val[0]=next[0];val[1]=next[1];
            assert(val[A(2*r*time+2*(a+n))]);
        }
        int actual=0;
        for(int a=begin;a<begin+length;++a){
            int v=2*r*time+2*a;
            actual+=A(v)!=A(v+2);
        }
        int cap=std::max(val[0],val[1])-1;
        assert(actual<=cap&&cap<=length);
        if(width==1)assert(cap+missed<=active&&active<=length);
        ++fixtures;
        edges+=length;
        exact+=cap==actual;
        if(k%360==359)std::printf("k=%d time=%d base=%d width=%d actual=%d upper=%d signed=%d\n",k,time,base,width,actual,cap,width==1?active-missed:-1);
        return cap;
    };
    if(k<=256) {
        int peak=0, actual=0;
        for(int a=1;a<k-1;++a)actual+=A(2*r*T+2*a)!=A(2*r*T+2*a+2);
        int f=test(r,1,k-2,0,T,A,B,Z,peak);
        assert(actual<=f);
        if(k<=6)assert(upper(1,k-2,T,0,k-2)==f);
        std::printf("whole %d %d %d %d\n",k,actual,f,peak);
    }
    if(k<=64){
        for(int w:{1,2,4}){
            int before=k;
            for(int b=T-1;b>=0;--b){
                int cap=upper(1,k-2,T,b,w);
                assert(cap<=before);
                before=cap;
            }
        }
    }
    if(k%360==359){
        for(int time:{k/3-1,T}){
            int peak=0, actual=0;
            for(int a=45;a<165;++a)actual+=A(2*r*time+2*a)!=A(2*r*time+2*a+2);
            int exactFull=test(r,45,120,0,time,A,B,Z,peak);
            int reducedFull=test(r,45,120,k/9,time,A,B,Z,peak);
            assert(actual<=exactFull&&exactFull<=reducedFull);
            std::printf("large %d %d %d %d %d %d\n",k,time,actual,exactFull,reducedFull,peak);
            for(int w:{1,2,4}){
                int reduced=upper(45,120,time,k/9,w);
                int full=upper(45,120,time,0,w);
                assert(exactFull<=full&&full<=reduced&&reducedFull<=reduced);
            }
        }
    }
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
        if(a%4==0 && a>=20)check(a/2,seed,rows);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    std::printf("intervals=%lld edges=%lld exact=%lld tiles=%lld updates=%lld states=%lld\n",
                fixtures,edges,exact,tiles,quotients,states);
}
