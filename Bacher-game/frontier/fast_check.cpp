// Verify the earlier phase estimate and the exact two-source update by ordinary legal moves.
// Table and move enumeration adapted from linked_check.cpp in this directory.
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

std::string check(int k,const Table& t,const std::string& prev) {
    int i=2*k,T=(k+2)/3+1,q=k/3,b=2*q+2,first=k-2*q;
    auto w=[&](int n,int r){return bool(t.cur[4*(i*n+r)]);};
    std::string f;
    for(int r=1;r<k;++r)f+=char('0'+w(T,r));
    if(k<12)return f;
    assert(int(prev.size())==k-2);
    auto G=[&](int r){return r+2*q<k-1 && prev.at(r+2*q-1)=='1';};
    auto W=[&](int r){return w(q,r);};
    auto F=[&](int r){return f.at(r-1)=='1';};
    int flips=0,suffix=0,changed=0,drops=0,paid=0,lit=0,side=0;
    bool left=false;
    std::vector<bool> used(k);
    std::string old;
    for(int r=1;r<k;++r) {
        int x=(b-1)*i+2*r;
        bool B=t.cur[2*x-1],J=t.cur[2*x-2];
        assert(B==bool(t.prev[2*x-3]));
        assert(bool(t.old[2*x-2])==!bool(t.old[2*(x-i)]));
        assert(F(r)==w(q+1,r) && F(r)==!bool(t.cur[2*x]));
        assert(F(r)==(W(r)||B||J));
        assert(!J || (r>=2 && left && !B));
        assert(!B || G(r));
        assert(!(left && G(r)) || B);
        assert(r<first || F(r)==W(r));
        lit+=B;side+=J;changed+=F(r)!=W(r);
        old+=char('0'+W(r));
        left=B;
        if(r+1==k)break;
        flips+=F(r)!=F(r+1);
        suffix+=r>=first && F(r)!=F(r+1);
        if(F(r) && !F(r+1)) {
            ++drops;
            if(W(r)&&!W(r+1))continue;
            int at=G(r)?r:r-1;
            assert(G(at)&&!G(at+1)&&!used[at]);
            used[at]=true;
            ++paid;
        }
    }
    assert(2*drops+int(F(k-1))==flips+int(F(1)));
    std::printf("%d %d %d %d %d %d %d %d %d %s %s\n",
        k,q,flips,suffix,changed,drops,paid,lit,side,f.c_str(),old.c_str());
    return f;
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<12 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+16*n;
    std::string prior;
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
        if(a%4==0 && a>=44)prior=check(a/4,seed,prior);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
