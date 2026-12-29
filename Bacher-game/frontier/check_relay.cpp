// Check six positions in the initial triangle and the smaller-row count.
// Legal moves and period checks adapted from check_stitch.cpp.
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



int limit;
struct Small {
    Row initial,odd,last,even,mixed;
    Row changed,paused;
};
Small dataSet[1801];
void collect(int k,const Table& tab){
    int i=2*k,T=(k+2)/3+1;
    auto E=[&](int t){return tab.at(2*i,2*t)!=0;};
    auto H=[&](int t){return tab.at(2*i,2*t+1)!=0;};
    auto &x=dataSet[k];
    for(int j=0;j<=limit;j++){
        x.even.push_back(E(2*j));
        x.mixed.push_back(H(2*j));
    }
    for(int s=0;s<k;s++){
        bool old=E(i+2*s),v=old;
        int missed=0;
        for(int q=2;q<=2*T;++q){
            bool next=E(q*i+2*s);
            if(s>0)assert(!(v&&next));
            missed+=!v&&!next;
            v=next;
        }
        if(s>0)assert((v==old)==(missed%2==1));
        x.initial.push_back(old);
        x.odd.push_back(E(i+2*s+1));
        x.last.push_back(v);
        x.changed.push_back(old==v);
        x.paused.push_back(missed>0);
    }
}

bool far(int k,int r){
    int b=2*r+4;
    return b*b+b+5<=2*k;
}
bool I(int k,int s){return dataSet[k].initial.at(s);}
bool F(int k,int s){return dataSet[k].last.at(s);}
bool diff(int k,int s){
    if(!dataSet[k].changed.at(s))return false;
    assert(dataSet[k].paused.at(s));
    return true;
}
bool sign(int k,int r){
    return !F(k-2,r+1)&&!F(k-1,r)&&!F(k,r-1)&&F(k,r);
}
bool change(int k,int r){
    return diff(k-2,r+1)||diff(k-1,r)||diff(k,r-1)||diff(k,r);
}
int clearSign(int k,int r){return sign(k,r)&&!change(k,r);}
bool visible(int k,int r){
    return I(k-1,r)&&I(k,r-1)&&!I(k,r)&&!dataSet[k-2].odd.at(r+1);
}
void verify(){
    int lamps=0,lit=0,gaps=0;
    int tests=0,first=0,second=0,groups=0,clean=0,overlap=0,repaired=0,edge=0,need=0;
    for(int r=4;far(limit,r);++r){
        int g=r*(2*r-3);
        for(int k=3;k<=limit;++k)if(far(k,r)){
            ++tests;
            if(visible(k,r)){
                ++lamps;
                assert(!dataSet[r].even[k-1]&&dataSet[r].even[k]);
            }
            bool f=I(k-2,r+1)&&I(k-1,r)&&I(k,r-1);
            if(f){
                ++first;
                assert(!dataSet[r].even[k-1]&&!dataSet[r-1].even.empty());
                assert(!dataSet[r-1].even[k]);
                assert(I(k,r)!=dataSet[r].even[k]);
            }
            if(k<limit&&I(k,r-1)&&I(k+1,r)){
                ++second;
                assert(!(dataSet[r].mixed[k]&&dataSet[r-1].even[k+1]));
            }
            if(sign(k,r)){
                ++groups;
                if(!change(k,r)){
                    ++clean;
                    assert(!dataSet[r].even[k-1]&&dataSet[r].even[k]);
                }
            }
            if(k+g+1<=limit&&k/r%2==0){
                int z=k+g;
                ++overlap;
                assert(dataSet[r].even[k]!=dataSet[r].even[z]);
                assert(dataSet[r-1].even[k]!=dataSet[r-1].even[z+1]);
                assert(!(f&&!I(k,r)&&I(z,r-1)&&I(z+1,r)));
                if(sign(k,r)&&!F(z,r-1)&&!F(z+1,r)){
                    ++repaired;
                    assert(change(k,r)||diff(z,r-1)||diff(z+1,r));
                    if(repaired==1)std::printf("first six signs: k=%d r=%d shift=%d\n",k,r,g);
                }
            }
            if(r>=5&&k+r<=limit){
                int a=(k-1)%(2*r);
                if(a>=1&&a<=r-2){
                    ++edge;
                    int n=clearSign(k,r)+clearSign(k+r,r);
                    int v=visible(k,r)+visible(k+r,r);
                    bool g=F(r,a)!=F(r,a+1);
                    assert(v<=int(g));
                    lit+=v;gaps+=g;
                    if(lit==1&&v)std::printf("first included witness k=%d r=%d a=%d offset=%d\n",k,r,a,visible(k+r,r)?r:0);
                    need+=n;
                    assert(n<=int(F(r,a)!=F(r,a+1)));
                }
            }
        }
    }
    std::printf("visible=%d included=%d smaller changes=%d\n",lamps,lit,gaps);
    std::printf("eligible=%d first=%d second=%d demand=%d clean=%d paired=%d six=%d edges=%d paid=%d\n",
        tests,first,second,groups,clean,overlap,repaired,edge,need);
}
int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+40*n+40;
    limit=n;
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
        if(a%4==0 && a>=12)collect(a/4,seed);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    verify();
}
