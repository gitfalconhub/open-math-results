// Hidden target prefix. Only its predecessor row supplies the computed labels.
// The target values are used to check the proof and compare the measurements.
// Legal-move reference table and period checks adapted from check_track.cpp.
#include <set>
#include <cstdint>
#include <map>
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




struct Tally {
    long long steps=0, jumps=0, resolved=0, joined=0, opposite=0, repeats=0;
    long long activeSkips=0, lostOnSkip=0, cases=0, bars=0, actual=0, scalar=0, solo=0, best=0, strict=0, narrow=0;
    int first=0;
    void show(int offset) const {
        std::printf("depth %d cases %lld bars %lld actual %lld signed %lld simple %lld exact %lld strict %lld narrow %lld steps %lld jumps %lld active %lld necessary %lld fixed %lld joined %lld opposite %lld repeats %lld\n",
         offset,cases,bars,actual,scalar,solo,best,strict,narrow,steps,jumps,activeSkips,lostOnSkip,resolved,joined,opposite,repeats);
    }
};
static const int depths[]={-1,0,1,2,4,8,16,32,64};
static Tally totals[9];
static int merge(int j,int x,int y,Tally &cnt){
    if(x<2)return x==1?0:y^1;
    if(y<2)return y==1?0:x^1;
    if(x==y){++cnt.joined;return x^1;}
    if(x==(y^1)){++cnt.opposite;return 0;}
    return 2*(j+1);
}
static void probe(int k,const Row &prev,const Row &odd,const Row &real){
    const int i=2*k,T=(k+2)/3+1;
    auto g=[&](int z){return (z/i)%2&&!prev[2*z+1]&&!odd[2*z+1];};
    auto lit=[&](int e){return (e&1)^(e<2?0:real[2*(e/2-1)]);};
    for(int pass=0;pass<9;++pass) {
        int back=depths[pass];
        if(back>=T)continue;
        Tally &cnt=totals[pass];
        const int start=2*T*i+2, stop=start+2*(k-2);
        const int b=back==-1?2*i+3:std::max(2*i+3,start-2*back*i);
        std::vector<int> tags(stop+1);
        for(int j=b-i;j<b;++j)tags[j]=2*(j+1);
        for(int j=b;j<=stop;++j) {
            bool skip=g(j-1), allowed=!prev[2*j]&&(!skip||g(j-2));
            int w=j-1-skip;
            bool predicted=allowed&&!real[2*(j-i)]&&!real[2*w];
            assert(predicted==bool(real[2*j]));
            ++cnt.steps;
            cnt.jumps+=allowed&&skip;
            if(allowed&&skip&&!real[2*(j-i)]) {
                ++cnt.activeSkips;
                cnt.lostOnSkip+=real[2*(j-2)]!=real[2*(j-1)];
            }
            int tag=allowed?merge(j,tags[j-i],tags[w],cnt):0;
            assert(lit(tag)==real[2*j]);
            tags[j]=tag;
            cnt.resolved+=tag<2;
        }
        int actual=0,old=0,cap=0,prevBit=-1,last=-1;
        int witnessStart=0;
        std::map<int,int> starts; 
        std::map<int,int> seen;
        std::set<int> distinct;
        std::vector<int> seq;
        for(int p=0;p<=k-2;++p){
            int col=start+2*p, tag=tags[col], root=tag/2, sign=(tag^p)&1;
            seq.push_back(tag);
            actual+=prevBit>=0&&prevBit!=lit(tag);
            prevBit=lit(tag);
            if(!root){
                old+=last>=0&&last!=sign;
                last=sign;
            }else if(!distinct.insert(root).second)++cnt.repeats;
            auto it=seen.find(root);
            if(it!=seen.end()&&it->second!=sign){
                ++cap;
                int startConflict=starts[root];
                assert(startConflict>=witnessStart&&startConflict<p);
                assert((seq[startConflict]>>1)==root);
                assert(((p^startConflict^tag^seq[startConflict])&1)==1);
                witnessStart=p;
                seen.clear();
            }
            seen[root]=sign;starts[root]=p;
        }
        // For comparison use only the fixed labels, with no common roots for unknowns.
        old=k-2-old;cap=k-2-cap;
        assert(actual<=cap&&cap<=old);
        cnt.cases++;cnt.bars+=k-2;cnt.scalar+=cap;cnt.actual+=actual;cnt.solo+=old;
        cnt.best+=cap==actual;cnt.strict+=cap<old;
        cnt.narrow+=3*cap<=k-2;
        if(back==-1||back==64)
            std::printf("full %d %d %d %d %d\n",back,k,actual,cap,old);
        if(cap<old&&!cnt.first) {
           std::printf("first %d %d %d %d %d\n",back,k,actual,cap,old);
           cnt.first=k;
        }
        if(k>=92){
            for(int which=0;which<3;++which){
                int at=(which==1?71:51)-1, width=which==2?40:20, loss=0,obs=0;
                seen.clear();
                for(int m=at;m<=at+width;++m){
                    int y=seq[m], root=y>>1, s=(m^y)&1;
                    if(m>at)obs+=lit(y)!=lit(seq[m-1]);
                    auto t=seen.find(root);
                    if(t!=seen.end()&&t->second!=s){++loss;seen.clear();}
                    seen[root]=s;
                }
                assert(obs<=width-loss);
                std::printf("fragment %d %d %d %d %d\n",back,k,which,obs,width-loss);
            }
        }
    }
}
int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    if(n<5 || n>1800) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+40*n+40;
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
        if(a%4==0 && a>=20)probe(a/4,seed.old,seed.prev,seed.cur);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    for(int d=0;d<9;++d)totals[d].show(depths[d]);
}
