// Check both signed formulas and the projected union bound on true moves.
// The legal move table follows corner_check.cpp in this directory.
// c++ -std=c++17 -O3 gap_check.cpp -o gap_check && ./gap_check 256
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

int main(int argc,char** argv) {
    const int n=argc>=2?std::atoi(argv[1]):256;
    if(n<68 || n>1024) return 2;
    const int A=4*n, B=8*n*((n+2)/3+1)+4*n+8;
    int edges=0,strips=0,rises=0,ones=0,twos=0,forms=0;
    int lastBad[4]={}, worst[4]={}, stand[4]={};
    Row northOdd(B+1), northEven(B+1);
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
        if (a % 4 == 0 && a>=20) {
            const int k=a/4, i=2*k, m=i-1, T=(k+2)/3+1;
            auto E=[&](int t) { return bool(seed.cur.at(2*t)); };
            auto N=[&](int t) { return bool(seed.old.at(2*t)); };
            auto H=[&](int t) { return bool(seed.old.at(2*t+1)); };
            auto Z=[&](int t) { return H(t)||bool(seed.prev.at(2*t+1)); };
            auto G=[&](int t) { return bool(northEven.at(2*t)); };
            auto Q=[&](int t) { return northOdd.at(2*t+1)||northEven.at(2*t+1); };
            auto ups=[&](int j) {
                int u=0;
                for(int r=1;r+1<k;++r)
                    u+=!E(2*j*i+2*r)&&E(2*j*i+2*r+2);
                return u;
            };
            const int U=ups(T);
            const int vFinal=2*U+E(2*T*i+2)-E(2*T*i+2*k-2);
            int firstDelta=0,secondDelta=0,thirdDelta=0,jointDelta=0;
            for(int j=T-1;j>=1;--j) {
                ++strips;
                auto y=[&](int r) { return (2*j+1)*i+2*r; };
                auto A0=[&](int r) { return E(y(r)-i); };
                auto C=[&](int r) { return E(y(r)+i); };
                auto B0=[&](int r) { return N(y(r)+i); };
                auto sigma=[&](int r) { return Z(y(r)-1); };
                auto tau=[&](int r) { int t=y(r)+i-1;return (t/m)%2!=1||Q(t);};
                auto J=[&](int r) { return G(y(r)+i)||N(y(r)+1); };
                auto source=[&](int r) { return J(r)||H(y(r)+i-1); };
                auto ready=[&](int r) { return !A0(r)&&(sigma(r)||!Z(y(r)-2)); };
                auto held=[&](int r) { return !C(r)&&!B0(r)&&!ready(r); };
                auto bank=[&](int r) {
                    return !C(r)&&!B0(r)&&(A0(r)||!sigma(r)||B0(r-1)); };
                auto store=[&](int r) { return bank(r)||(B0(r)&&!tau(r)); };
                auto word=[](auto pred,int r) {
                    std::string s;
                    for(int q=r;q<=r+2;++q)s+=pred(q)?'1':'0';
                    return s;
                };
                if(k==10 && j==1){
                    assert(word(A0,1)=="100" && word(C,1)=="101" && word(J,1)=="110");
                    assert(word(sigma,1)=="110" && word(tau,1)=="111");
                    ++forms;
                }
                if(k==68 && j==3) {
                    assert(word(A0,64)=="110" && word(C,64)=="101" && word(J,64)=="100");
                    assert(word(sigma,64)=="000" && word(tau,64)=="100");
                    ++forms;
                }
                int P=0,F=0,toll=0,skip=0,refund=0;
                for(int r=1;r+1<k;++r){
                    const int z=y(r), x=z+i, s=r+1;
                    bool old=!A0(r)&&A0(s), cur=!C(r)&&C(s);
                    bool west=(B0(r)||source(r))&&!N(z+1)&&(Z(z)||!sigma(r));
                    bool mixed=N(x+1)&&!sigma(s);
                    bool possible=!B0(s)&&(B0(r)||ready(r))&&(!ready(s)||west||mixed);
                    bool unused=(possible||held(r))&&(C(r)||(!C(s)&&!held(s)));
                    assert(cur+held(s)+unused==possible+held(r));
                    bool eligible=!A0(r)&&!B0(r-1);
                    bool allowed=!B0(s)&&(B0(r)||(sigma(r)&&((eligible&&A0(s))||
                        (!sigma(s)&&!A0(s)&&(eligible||(!Z(z)&&!N(z+2)))))));
                    bool event=cur||bank(s);
                    int waste=(allowed&&(bank(r)||!event))+(bank(r)&&!event);
                    assert(cur+bank(s)+waste==allowed+bank(r));
                    bool loss1=B0(r)&&!B0(s), loss2=sigma(r)&&!sigma(s);
                    if(allowed&&!old) {
                        assert(loss1||loss2);
                        if(loss1)assert(!source(r)&&source(s));
                    }
                    bool shift=(!J(r)&&J(s))||loss2||(tau(r)&&!tau(s));
                    bool fee=shift&&!old;
                    assert(cur+store(s)<=old+fee+store(r));
                    P+=possible;F+=allowed;toll+=fee;
                    skip+=unused;refund+=waste;
                    ++edges;rises+=cur;ones+=possible;twos+=allowed;
                }
                int start=ups(j),end=ups(j+1);
                int p=P+held(1)-held(k-1)-start;
                int f=F+bank(1)-bank(k-1)-start;
                int g=toll+store(1)-store(k-1);
                assert(start+p-skip==end && start+f-refund==end);
                assert(start+g>=end);
                firstDelta+=p;secondDelta+=f;thirdDelta+=g;
                jointDelta+=std::min(p,f);
                assert(U<=start+firstDelta&&U<=start+secondDelta&&
                       U<=start+thirdDelta&&U<=start+jointDelta);
                for(int h=0;h<4;++h) {
                    if(j!=std::max(1,k/(h+5)))continue;
                    const int cap=2*(start+jointDelta)+1;
                    assert(vFinal<=cap);
                    if(10*cap>=3*(k-2))lastBad[h]=k;
                    if(10*(2*(start+thirdDelta)+1)>=3*(k-2))stand[h]=k;
                    if(k>=128)worst[h]=std::max(worst[h],(10000*cap+k-3)/(k-2));
                }
            }
        }
        northEven.swap(northOdd);
        northOdd.swap(seed.old);
        unit.save(a);twoOnes.save(a);seed.save(a);
    }
    assert(forms==2);
    std::printf("k=5..%d strips=%d edges=%d rises=%d possible=%d allowed=%d fixtures=%d\n",
        n,strips,edges,rises,ones,twos,forms);
    for(int h=0;h<4;++h)
        std::printf("divisor %d joint last>=30%% %d, joint ceil(bp) k>=128 %d, union last>=30%% %d\n",
            h+5,lastBad[h],worst[h],stand[h]);
}
