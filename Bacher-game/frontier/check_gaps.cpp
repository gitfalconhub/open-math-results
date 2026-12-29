// Check the paired gap count against the legal moves, without using
// algebraic row recurrences to generate any of the entries.
// Table and move loops are adapted from check_flow.cpp in this directory.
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



static constexpr int depth=6;
using Rows=std::array<Row,depth+1>;

struct Slice {
    int i;
    const Rows& bits;
    bool e(int r,int x) const { return bits.at(r-i+depth).at(2*x); }
    bool h(int r,int x) const { return bits.at(r-i+depth).at(2*x+1); }
    bool left(int r,int x) const {
        return e(r,x)&&!e(r,x+1)&&!e(r,x+2);
    }
    bool right(int r,int x) const {
        return !e(r,x)&&!e(r,x+1)&&!e(r,x+2)&&e(r,x+3);
    }
    bool gap(int r,int x) const {
        return !e(r,x+1)&&!e(r,x+2)&&(e(r,x)||e(r,x+3));
    }
    bool need(int r,int x) const {
        bool a=left(r,x+r+1),b=right(r,x+r-1);
        assert(!a||!b);
        return a||b;
    }
    int amount(int r,int y) const {
        int value=left(r,y+r-1)+left(r,y+r);
        for(int u=y;u<y+r-1;++u) value+=gap(r,u);
        return value;
    }
    int place(int x,int r) const {
        return x+(i*(i+1)-r*(r+1))/2;
    }
    int total(int x) const {
        int sum=0;
        for(int r=i-depth+1;r<=i;r++)sum+=amount(r,place(x,r));
        return sum;
    }
};

void check(int k,const Table& tab,const Rows& rows) {
    const int i=2*k,T=(k+2)/3+1;
    const Slice s{i,rows};
    const int lo=2*i+1,hi=2*i*T+1;
    auto B=[&](int x){return s.e(i-1,x);};
    auto G=[&](int x){return x/i%2 && !s.h(i-1,x) && !tab.prev.at(2*x+1);};
    auto event=[&](int u){
        return s.gap(i-1,u) || (!B(u+1)&&G(u+2)&&(!G(u)||G(u-1)))
             || (!B(u+2)&&G(u-1)&&!G(u+1));
    };
    int V=0;
    for(int j=1;j<k-1;++j)
        V+=s.e(i,hi-1+2*j)!=s.e(i,hi+1+2*j);
    int A=s.amount(i,hi),terminal=A;
    int full=V;
    for(int j=k-1;j<=k;++j)
        full+=s.e(i,hi-1+2*j)!=s.e(i,hi+1+2*j);
    assert(full==A && A%2==1);
    int opt=-1,earn=0,strict=0,signs=0;
    int threshold=2*i*((k+6)/7)+1;
    int initial=0,future=0,charges=0,diff=0,oneGain=0;
    int area=0,collisions=0,alone=0,applied=0,retired=0,maxlen=0;
    int M=s.total(hi),atLast=M;
    for(int x=hi-1;x>=lo;--x) {
        bool yes=s.gap(i,x),req=s.need(i,x),pay=event(x+i);
        A+=int(yes)-int(req);
        assert(A>=0);
        assert(!req||yes||pay);
        charges+=pay;
        oneGain+=req&&!yes;
        assert(V<=A+oneGain&&oneGain<=charges);
        if(10*(A+charges)<3*(k-2)){
            opt=x;
            earn=charges;
        }
        if(x==threshold) {
            initial=A;
            future=charges;
            for(int j=1;j<k;j++)diff+=s.e(i,hi-1+2*j)!=s.e(i,x-1+2*j);
        }
        if(x==lo||x==threshold||x%i==0)assert(A==s.amount(i,x));
        if(k>180 && x<threshold-2*i)continue;
        ++area;
        const int first=i-depth;
        bool avail=s.gap(first,s.place(x,first)),prior=avail;
        int cost=avail,save=0,last=avail?-1:first;
        int step=0,raised=0;
        for(int r=first+1;r<=i;r++){
            int y=s.place(x,r),u=y+r;
            assert(u==s.place(x,r-1));
            bool stock=s.gap(r,y),demand=s.need(r,y);
            bool miss=demand&&!avail&&!stock;
            if(!demand&&avail)++save;
            if(miss) {
                ++cost;
                assert(last>=first);
                int len=r-last;
                if(len>maxlen)maxlen=len;
                if(prior) {
                    assert(len>=2);
                    ++collisions;
                } else {
                    ++alone;
                    assert(len==1);
                    assert((!s.h(r,u)&&s.h(r,u+2))||(s.h(r,u-1)&&!s.h(r,u+1)));
                }
            }
            step+=int(demand)-int(stock);
            raised+=demand&&!stock;
            avail=stock&&(!demand||avail);
            if(avail)last=-1;
            if(!stock)last=r;
            prior=stock;
        }
        save+=avail;
        signs+=raised;
        strict+=(step>0?step:0);
        assert(step==cost-save);
        M-=step;
        applied+=cost;
        retired+=save;
        assert(M>=0&&atLast+retired==M+applied);
        if(x==lo||x==threshold||x%i==0)assert(M==s.total(x));
    }
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",k,V,terminal,initial,future,diff,hi-lo,oneGain,charges,area,alone,collisions,maxlen,applied,retired,opt,earn,strict,signs);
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
        if(a%4==0 && a>=20)check(a/4,seed,rows);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
