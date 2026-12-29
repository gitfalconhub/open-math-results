// Check the movable time identity directly from legal game moves.
// The triangle, period and move loops are from fast_check.cpp in this directory.
// Build with c++ -O3 -std=c++17. Use a maximum k from 12 to 1800.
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

struct Phase {
    int row = 0, last = -1;
    Row historyLength;
    // The even physical row supplies E,H and the next odd row supplies D.
    void init(int g, const Table& t) {
        row=g;
        last=g-1;
        historyLength.assign((t.cur.size()-1)/2,0);
        int history=0;
        for(int x=g;x<int(historyLength.size());++x) {
            bool e=t.prev.at(2*x), h=t.prev.at(2*x+1), d=t.cur.at(2*x+1);
            bool ok=(x%2 ? !(e||h||d) :
                     e!=bool(t.prev.at(2*(x-g))) && h==bool((x/g)%2 && !e) && d!=h);
            history=ok ? history+1 : 0;
            historyLength[x]=std::min(11,history);
            if(!ok)last=x;
        }
        assert(last<onset(g));
    }
    bool windows(int w, int i) const {
        return historyLength.at(w+4)>=11 && historyLength.at(w-i+4)>=11 && historyLength.at(w-2*i+4)>=9;
    }
};

void check(int k,const Table& t,const Phase& phase) {
    int i=2*k, q=k/3;
    assert(phase.row==i-4);
    auto w=[&](int j,int r){return bool(t.cur.at(4*(i*j+r)));};
    auto f=[&](int r){return w(q+1,r);};
    int total=0, local=0, paid=0, diff=0, uncert=0, missed=0;
    int first=0, earlyV=-1, firstSquare=0, countSquare=0, low=0;
    for(int j=12;j<=q;++j) {
        int lo=k+4-2*j, hi=k-j-7, tight=hi-2;
        int anchor=0, changes=0;
        for(int r=lo;r<=hi;++r) {
            int W=2*i*j+2*r, Y=W-2*i;
            bool ready=phase.windows(W,i);
            bool tail=(Y-4>phase.last);
            if(tail || (k%3<=1 && j==q))assert(ready);
            if(k%3<=1 && j==q)assert(tail);
            assert(f(r)==w(q,r) && f(r)==w((k+2)/3+1,r));
            bool step=w(j,r)!=w(j-1,r);
            ++total;
            if(ready) {
                ++local;
                assert(!step);
                // Odd row 2k-1 is two heap rows before the current one.
                if(t.old.at(2*(W-2))) {
                    ++paid;
                    assert(t.old.at(2*Y));
                }
            }
            diff+=step;
            if(!tail || r>tight) {
                ++uncert;
                missed+=w(j-1,r)!=f(r);
                continue;
            }
            assert(w(j-1,r)==f(r));
            if(!anchor)anchor=r;
            if(r>anchor)changes+=w(j-1,r)!=w(j-1,r-1);
        }
        if(!anchor || anchor==tight)continue;
        int len=tight-anchor;
        if(!first){first=j;earlyV=changes;}
        if(len*len>=k) {
            if(!firstSquare)firstSquare=j;
            countSquare++;
            low+=(5*changes<=len);
        }
    }
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        k,phase.last,total,local,paid,diff,uncert,missed,
        first,earlyV,firstSquare,countSquare,low);
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<12 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+16*n;
    Table unit(A,B), twoOnes(A,B), seed(A,B);
    Phase prev[3];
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
        if(a%4==1 && a>=137)prev[(a/4)%3].init(a/2,seed);
        if(a%4==0 && a>=144)check(a/4,seed,prev[(a/4-2)%3]);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
