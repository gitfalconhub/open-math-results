// Check interval weights and local certificates against legal moves.
// Table, move lists and row sampling adapted from check_rise.cpp.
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
    int k=r/2,T=(k+2)/3+1;
    auto A=[&](int t){return tab.at(2*r,2*t)!=0;};
    auto B=[&](int t){return rows[0].at(2*t)!=0;};
    auto G=[&](int t){return t/r%2 && !rows[0].at(2*t+1) && !tab.prev.at(2*t+1);};
    auto U=[&](int t){return A(t-r-1);};
    auto P=[&](int t){return B(t+r-2);};
    auto K=[&](int t){return A(t)&&!A(t-2)&&!P(t);};
    auto L=[&](int t){return A(t-3)&&!A(t-1)&&P(t);};
    auto D=[&](int t){return B(t)&&!P(t)&&U(t)&&U(t+2);};
    auto can=[&](int t){return !B(t)&&(!G(t-1)||G(t-2));};
    auto pair=[&](int t){return can(t)&&can(t+2)&&!G(t+1);};
    auto test=[&](int t){
        if(P(t))return !B(t-3)&&G(t-2)&&(can(t-3));
        if(B(t)){
            if(!B(t-2)&&!B(t-r-1)&&!B(t-r+1))
                return pair(t-r-1);
            return B(t-2)&&P(t-2)&&(pair(t-r-1));
        }
        if(!can(t))return false;
        if(B(t-1)&&!B(t-3))return true;
        if(B(t-2)&&P(t-2)&&(pair(t-r-3)))return true;
        if(!B(t-1)&&G(t-2)&&(B(t-2)||can(t-3)||can(t-r-2)))return true;
        return !B(t-2)&&G(t-3)&&((!G(t-1)&&(B(t-1)||can(t-r-1))));
    };
    auto loss=[&](int t){
        if(B(t-1)&&G(t-1)&&can(t-r-2))return true;
        if(B(t-3)||!can(t-r-1))return false;
        bool w=can(t-4)||G(t-4)||(B(t-2)&&!P(t-2)&&pair(t-r-3));
        return P(t)?w:B(t)||G(t-1)||(!B(t-2)&&w);
    };
    auto dest=[&](int t){return P(t)?t+r-1:B(t)?t+2:t+r+1;};
    auto real=[&](int t){return K(t)||L(t)||D(t);};
    const int x=(2*((k+6)/7)+1)*r-1, start=x+r+1;
    const int a=2*r*T+2, R=a+2+r, n=k-2, end=a+2*n+2;
    assert(r+5<=x&&x<=a+1&&start<=end);
    // Backward scan. Land at a particular oriented edge in the cut
    // [R,R+2n), or miss the interval. Each destination is known from B.
    std::vector<int> land(R+r+1);
    for(int t=R;t<=R+r;t++)land[t]=t-R;
    for(int t=R-1;t>=x;t--)land[t]=land[dest(t)];
    std::vector<int> mass(2*n),born(2*n),died(2*n);
    int rawPlus=0,rawMinus=0,offers=0,stops=0,seeds=0,adds=0,ends=0;
    for(int t=x;t<R;t++){
        int j=land[t];
        if(t<start){
            if(dest(t)>=start&&j<2*n&&real(t)){mass[j]++;seeds++;}
            continue;
        }
        int in=K(t-r-1)+L(t-r+1)+D(t-2);
        int out=K(t)+L(t)+D(t);
        assert(in<=1&&out<=1);
        bool b=test(t),z=loss(t);
        assert((out<=in||b)&&(in<=out||z));
        rawPlus+=b;rawMinus+=z;
        if(j>=2*n)continue;
        offers+=b;stops+=z;
        born[j]+=out>in;died[j]+=out<in;
        adds+=out>in;ends+=out<in;
    }
    // Forward scan. For inference the only observations of row r
    // are the r+3 entries from x-2 to x+r inclusive.
    auto inside=[&](int t){return x-2<=t&&t<start;};
    auto pin=[&](int t){return inside(t)&&A(t);};
    auto must=[&](int t){
        return pin(t)||(t>=2*r+1&&!B(t)&&!G(t-1)&&pin(t-r-1));
    };
    auto no=[&](int t){
        return (inside(t)&&!A(t))||(t>=r+3&&
            (!can(t)||must(t-1)||must(t+1)||must(t-r)));
    };
    // -1 unknown, 0 negative, 1 positive. Short-circuit on blockers.
    auto read=[&](auto self,int t,int d,bool mixed)->int{
        if(mixed){if(t>r&&!G(t))return 0;}
        else {
            if(no(t))return 0;
            if(must(t))return 1;
        }
        if(!d||t<=r)return -1;
        if(!mixed&&B(t))return 0;
        int u=self(self,t-1,d-1,mixed);
        if(u==1)return 0;
        int v=self(self,mixed?t:t-r,d-1,false);
        if(v==1)return 0;
        int w=mixed?0:self(self,t-1,d-1,true);
        if(w==1)return 0;
        return u==0&&v==0&&w==0?1:-1;
    };
    auto decide=[&](int t,int d){
        bool m=P(t),c=!m&&B(t);
        if(c&&!pair(t-r-1))return 0;
        int u=read(read,m?t-3:c?t-r-1:t,d,false);
        if(u==0)return 0;
        int v=read(read,m?t-1:c?t-r+1:t-2,d,false);
        if(v==!c)return 0;
        return u==1&&v==c?1:-1;
    };
    // For each depth, 0 denotes excluded, 1 possible and 3 certain.
    // Set presence of an incoming edge by OR over earlier destinations.
    Row small(end+r+2),exact(end+r+2);
    auto seed=[&](int t){
        if(dest(t)<start)return false;
        if(P(t))return L(t);
        if(B(t))return D(t);
        return K(t);
    };
    int queries=0,unsettled=0,deepest=0;
    for(int t=x;t<end;t++){
        int j=dest(t);
        if(t<start){
            if(seed(t)){small[j]|=3;exact[j]|=3;}
            continue;
        }
        bool b=test(t),z=loss(t);
        int state=exact[t];
        // Until a first ambiguity, the actual incoming state is forced.
        assert(state==0||state==3);
        if((state==0&&b)||(state==3&&z)){
            queries++;
            int d=0,v=decide(t,0);
            if(v<0)unsettled++;
            while(v<0&&d<48)v=decide(t,++d);
            assert(v>=0);
            deepest=std::max(deepest,d);
            state=3*v;
        }
        // Compare the predicted presence at *each* vertex with the
        // independently computed answer. No comparison steers the scan.
        assert((state>0)==real(t));
        exact[t]=state;
        exact[j]|=state;
        int p=small[t];
        if((p==0&&b)||(p==3&&z)||p==1){
            int v=decide(t,0);
            p=v<0?1:3*v;
        }
        assert(!(p&2)||real(t));
        assert((p&1)||!real(t));
        small[t]=p;
        small[j]|=p;
    }
    int lower=0,upper=0,g0=0,g1=0,actual=0;
    for(int j=0;j<n;j++){
        int t=a+2*j+2;
        bool up=!A(t-2)&&A(t),dn=A(t-2)&&!A(t);
        assert(mass[2*j]+born[2*j]==dn+died[2*j]);
        assert(mass[2*j+1]+born[2*j+1]==up+died[2*j+1]);
        assert((exact[t]>0)==up&&(exact[t+1]>0)==dn);
        actual+=up+dn;
        lower+=(small[t]>>1)+(small[t+1]>>1);
        upper+=(small[t]&1)+(small[t+1]&1);
        g0+=small[t+(g0&1)]&1;
        g1+=small[t+1-(g1&1)]&1;
    }
    int fast=std::max(g0,g1);
    assert(lower<=actual&&actual<=fast&&fast<=upper);
    assert(actual+ends==seeds+adds);
    assert(seeds<=actual+stops&&actual<=seeds+offers);
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        k,actual,seeds,adds,ends,offers,stops,rawPlus,rawMinus,
        lower,upper,fast,queries,unsettled,deepest,R-start,end-start,2*n);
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
}
