// Check the preceding-row bound against an independent evaluation of
// all legal moves. Table and the direct game recurrence are from
// twin_moves.cpp in this directory. Build with c++ -O3 -std=c++17.
// Leave assertions enabled. Supply the largest row index, 5 through 1800.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <array>
#include <string>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <utility>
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


// The states are 0 (neither), 1 (E) and 2 (H). A subset has mask 1..7.
// This table uses no cutoff-rank formula.
struct Transitions {
    unsigned char image[4][8][8]{};
    Transitions() {
        for(int q=0;q<4;++q) for(int w=1;w<8;++w) for(int x=1;x<8;++x)
            for(int l=0;l<3;++l) if(w&(1<<l))
                for(int r=0;r<3;++r) if(x&(1<<r)) {
                    const bool e=!(q&1) && !l && r!=1;
                    const bool h=(q&2) && l!=2 && !e;
                    image[q][w][x]|=1<<(int(e)+2*int(h));
                }
    }
} const alternatives;

struct Ranks { int noE=0, noH=0, noZero=0; };

// Exact maximum variation among completions of individual locked sites.
// Trying both first bits is equivalent to initializing at the first site.
struct Word {
    int unknown=0;
    int score[2]={0,0};
    std::string marks;
    void take(char bit) {
        if(!marks.empty()){
            int a=score[0],b=score[1];
            score[0]=std::max(a,b+1);
            score[1]=std::max(a+1,b);
        }
        if(bit=='?')++unknown;
        else score[1-(bit-'0')]=-10000;
        marks+=bit;
    }
    int best() const {return std::max(score[0],score[1]);}
};

using Pair=std::array<Word,2>;

// At this stage the ordinary game row for 4k has not been read.
Pair predict(int k,const Row& even,const Row& odd) {
    int i=2*k, T=2*((k+2)/3+1), stop=i*T+i-2;
    const std::array<int,2> cuts{2*i+1,std::max(2*i+1,i*(k/4))};
    Pair result;
    std::vector<Ranks> q(i);
    Row choices(i,7);
    assert(2*stop+1<int(even.size()));
    for(int j=cuts[0];j<=stop;++j){
        int c=j%i, left=c?c-1:i-1;
        bool P=even[2*j];
        bool B=((j/i)%2) && !(even[2*j+1] || odd[2*j+1]);
        Ranks w=q[left],x=q[c];
        int rem=std::min(w.noE,std::max(w.noZero,P?0:x.noE));
        int noE=P?j:std::max(w.noZero,std::min(x.noH,x.noZero));
        int noH=B?rem:j;
        int noZero=std::min(w.noH,B?j:rem);
        q[c]={noE,noH,noZero};
        if(j>=cuts[1]){
            int u=alternatives.image[int(P)+2*int(B)][choices[left]][choices[c]];
            assert(u==((noZero<cuts[1])+2*(noE<cuts[1])+4*(noH<cuts[1])));
            choices[c]=u;
        }
        if(j>i*T && c%2==0){
            int yesE=std::min(noH,noZero);
            assert(std::min(yesE,noE)==0);
            for(int a=0;a<2;++a){
                int b=cuts[a];
                result[a].take(yesE>=b?'1':noE>=b?'0':'?');
            }
        }
    }
    return result;
}

int main(int argc,char** argv) {
    const int n=argc==2?std::atoi(argv[1]):40;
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
    Pair forecasts;
    std::puts("# k changes unknown1 maximum1 unknown2 maximum2 F");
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
        if(a%4==3 && a>=19) forecasts=predict((a+1)/4,seed.prev,seed.cur);
        if(a%4==0 && a>=20) {
            const int k=a/4, start=8*k*((k+2)/3+1);
            std::string word;
            int changes=0;
            for(int r=1;r<k;++r){
                char c=char('0'+seed.cur[start+4*r]);
                if(r>1)changes+=c!=word.back();
                word+=c;
                for(auto& q:forecasts) {
                    assert(int(q.marks.size())==k-1);
                    assert(q.marks[r-1]=='?' || q.marks[r-1]==c);
                }
            }
            std::printf("%d %d",k,changes);
            for(auto& q:forecasts) {
                assert(q.best()>=changes);
                if(q.unknown==0)assert(q.best()==changes);
                std::printf(" %d %d",q.unknown,q.best());
            }
            std::printf(" %s\n",word.c_str());
            if(k%10==0)std::fflush(stdout);
        }
        unit.save(a); twoOnes.save(a); seed.save(a);
    }
}
