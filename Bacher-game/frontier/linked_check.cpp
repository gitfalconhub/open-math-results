// Verify the clock bounds and the exact interval identity by ordinary legal moves.
// Table and move enumeration adapted from run_check.cpp in this directory.
// Build with c++ -O3 -std=c++17. Use a maximum k from 5 to 1800 and budget 0 to 31.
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

// Binary mask codes: 0 undecided, 1 forced zero, 2 forced one.
using Mask = std::vector<unsigned char>;
int greedyMax(const std::vector<int>& begin,const Mask& mask,int a,int b) {
    int left=0,right=0;
    for(int j=begin[a];j<=a;++j)if(mask[j]!=2){left=j;break;}
    for(int j=begin[b];j<=b;++j)if(mask[j]!=2)right=j;
    int best=0;
    for(int pair=0;pair<4;++pair) {
        if(((pair&1)&&!left)||((pair&2)&&!right))continue;
        int last=0,count=0,done=0,hole=0,stop=0;
        for(int j=1;j<=b;++j){
            if(mask[j]==1||((pair&1)&&left==j)||((pair&2)&&right==j))stop=j;
            if(j<a)continue;
            while(done+1<begin[j]){
                ++done;
                if(mask[done]!=2)hole=done;
            }
            if(stop<begin[j]&&(!last||last<hole)) {
                ++count;last=j;
            }
        }
        best=std::max(best,2*count-2+int(bool(pair&1))+int(bool(pair&2)));
    }
    return best;
}
int switches(const Mask& m,int a,int b){
    int best=0;
    for(int v=0;v<2;++v){
        int last=v,score=0;
        if(m[a]&&m[a]-1!=v)continue;
        for(int r=a+1;r<=b;++r){
            int next=m[r]?m[r]-1:1-last;
            score+=last!=next;last=next;
        }
        best=std::max(best,score);
    }
    return best;
}

template<class North,class Odd,class Observe>
void mask_bound(int k,North N,Odd Z,Observe W,const std::vector<int>& front,
        const std::vector<int>& begin,int var,int budget) {
    const int i=2*k,T=(k+2)/3+1;
    std::vector<Mask> prev(budget+1,Mask(i+1)),cur=prev,cut(budget+1,Mask(k)),final=cut;
    unsigned char west[4][32]={};
    auto open=[&](int j){return ((j/i)&1)&&!Z(j);};
    for(int t=2;t<=2*T;++t)for(int e=0;e<i;++e) {
        int j=i*t+e;
        bool h=open(j-1);
        bool block=N(j)||(h&&!open(j-2));
        int step=h?2:1;
        for(int w=0;w<=budget;++w){
            int lag=prev[w][e];
            int l=w<step?0:west[(j-step)%4][w-step];
            int val=j<=2*i?0:(block||l==2||lag==2)?1:(l==1&&lag==1)?2:0;
            west[j%4][w]=val;
            cur[w][e]=val;
            if(t%2==0&&e%2==0&&e>=2){
                assert(!val||W(t/2,e/2)==bool(val-1));
                if(front[e/2]==t/2)cut[w][e/2]=val;
                if(t==2*T)final[w][e/2]=val;
            }
        }
        if(e==i-1)std::swap(cur,prev);
    }
    int previous=k;
    for(int w=0;w<=budget;++w){
        int K=greedyMax(begin,cut[w],1,k-1);
        assert(K>=var&&K<=previous);
        previous=K;
        int F=switches(final[w],1,k-1);
        int blank=0,bound=0;
        for(int r=1;r<k;r++){
            blank+=cut[w][r]==0;
            bound+=final[w][r]==0;
        }
        if(w<=3||w==5||w==11||w==budget)
          std::printf(" %d %d %d %d %d",w,K,F,blank,bound);
    }
}

void check(int k,const Table& table,int budget) {
    int i=2*k, T=(k+2)/3+1;
    auto w=[&](int n,int r){return bool(table.cur[4*(i*n+r)]);};
    auto N=[&](int j){return bool(table.old[2*j]);};
    auto Z=[&](int j){return table.prev[2*j+1]||table.old[2*j+1];};
    auto gate=[&](int j){return ((j/i)%2==1)&&!Z(j);};
    auto reset=[&](int j){return N(j)||(gate(j-1)&&!gate(j-2));};
    auto freeStep=[&](int j){return !reset(j)&&reset(j-(gate(j-1)?2:1));};
    std::vector<int> h(k,1),c(k,1),u(k,1);
    int last=1,total=0,fchanges=0,achanges=0,rises=0,drops=0,vis=0;
    int back=0,broken=0,wrong=0,count=0,moves=0,local=0,edges=0;
    std::string F,A,raw;
    for(int r=1;r<k;++r) {
        for(int n=1;n<T;++n) {
            int x=(2*n+1)*i+2*r,y=x+i;
            bool gain=!N(y)&&!freeStep(x);
            bool split=N(y)&&!N(y-2)&&!N(x-i)&&!N(x-i+2);
            if(gain||split)u[r]=n+1;
            if(!freeStep(x)||N(y))h[r]=n+1;
            else {
                ++count;
                assert(w(n+1,r)==(w(n,r)&&(w(n+1,r-1)||N(y-1))));
            }
            if(w(n+1,r)&&!w(n,r))assert(gain);
            if(!w(n+1,r)&&w(n+1,r-1)&&w(n,r)&&w(n,r+1))assert(split);
        }
        c[r]=std::max(h[r],h[r-1]-1);
        total+=c[r]; last=std::max(last,c[r]);
        bool f=w(T,r),z=w(c[r],r),old=w(h[r],r);
        assert(!f||z);
        if(r>1){
            bool left=w(T,r-1),a=w(c[r-1],r-1);
            assert(!left||f==z);
            if(left&&!f)assert(a&&!z);
            if(left&&old!=f)++wrong;
            fchanges+=left!=f;achanges+=a!=z;
            drops+=left&&!f;vis+=a&&!z;
            back+=h[r-1]>h[r]+1;rises+=h[r-1]<h[r];
            edges+=c[r-1]<c[r]||c[r-1]>c[r]+1;
        }
        moves+=old!=z;
        F+=char('0'+f);A+=char('0'+z);raw+=char('0'+old);
        if(w(u[r],r)){
            bool on=r>1&&w(u[r-1],r-1),join=on;
            if(on) {
                for(int t=u[r]+1;t<u[r-1];++t)join=join&&w(t,r-1);
                for(int t=u[r-1];t<u[r];++t)join=join&&w(t,r);
            }
            local+=!join;
            broken+=on&&!join;
        }
    }
    int rhs=achanges+(A.front()=='1');
    assert(drops<=vis&&fchanges+(F.front()=='1')<=rhs);
    assert(fchanges+(F.front()=='1')+(F.back()=='1')<=2*local);
    // Traverse one row of request deadlines at a time. If the
    // request is new, the smaller site at the same time is ready.
    int deepest=0,totalDepth=0,nontrivial=0,cutSum=0,frontTop=0,high=0;
    int gap=0,extra=0,probes=0,limit=0,clone=0,exactDrops=0;
    std::vector<int> front(k,1),begin(k,1),prefix(k,0);
    std::string input;
    for(int r=1;r<k;++r){
        front[r]=std::max(h[r],front[r-1]-1);
        if(r==1){
            for(int q=1;q<=T;++q)if(!N(2*q*i+1))front[1]=q>front[1]?q:front[1];
        }
        int top=front[r];
        cutSum+=top;frontTop=std::max(frontTop,top);
        bool on=w(top,r);
        prefix[r]=prefix[r-1]+!on;
        input+=char('0'+on);extra+=on!=w(T,r);
        begin[r]=r;
    }
    for(int q=1;q<=T;++q)for(int r=1;r<k;++r){
        if(q<front[r])continue;
        if(q>front[r]&&!N(2*q*i+2*r-1)){
            assert(r>1&&q>=front[r-1]&&begin[r-1]<=begin[r]);
            begin[r]=begin[r-1];
        }
        int b=begin[r];
        assert(b>=1&&b<=r);
        assert(w(q,r)==(prefix[r]==prefix[b-1]));
        ++probes;
    }
    for(int r=1;r<k;++r){
        int b=begin[r];
        assert(r==1||begin[r-1]<=b);
        int len=r-b+1;
        totalDepth+=len;deepest=std::max(deepest,len);nontrivial+=len>1;
        if(r>1&&F[r-1]=='1'&&F[r-2]=='0')assert(b>begin[r-1]);
        if(r>2&&F[r-1]=='1'&&F[r-2]=='0'&&F[r-3]=='1'){
            ++gap;assert(b==r);
        }
        if(r<k-1){
            bool fall=(prefix[r]==prefix[b-1]&&input[r]=='0');
            assert(fall==(F[r-1]=='1'&&F[r]=='0'));
            exactDrops+=fall;
        }
        if(r==1||b>limit+1){++high;limit=r;}
        clone+=input[r-1]!=A[r-1];
    }
    assert(exactDrops==drops);
    assert(2*high>=fchanges+(F.front()=='1')+(F.back()=='1'));
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %s %s %s %d %d %d %d %d %d %d %d %d %d %s",
       k,T,last,total,fchanges,achanges,drops,vis,rhs,rises,back,wrong,count,moves,
       local,broken,edges,F.c_str(),A.c_str(),raw.c_str(),
       deepest,totalDepth,nontrivial,cutSum,frontTop,high,gap,extra,probes,clone,input.c_str());
    mask_bound(k,N,Z,w,front,begin,fchanges,budget);
    std::puts("");
}

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):40;
    const int budget=argc>=3?std::atoi(argv[2]):11;
    if(budget<0||budget>31)return 2;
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
        if(a%4==0 && a>=20)check(a/4,seed,budget);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
}
