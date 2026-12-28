// Check predictions based on four or fourteen input columns per
// quotient before the target game row has been evaluated. The legal
// moves and Table are from history_check.cpp. Keep assertions enabled.
// Build with c++ -O3 -std=c++17. Pass a maximum k from 5 to 1800.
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



// Two minimal horizontal costs suffice. A move to j-i costs zero.
// Above the largest requested budget 11 we can saturate at 12.
struct Need { int zero=12, one=12; };
struct Forecast { std::string thin, wider; };
Forecast predict(int k,const Row& even,const Row& odd) {
    int i=2*k,T=2*((k+2)/3+1),stop=i*T+i-2;
    auto P=[&](int j){ return even[2*j]!=0; };
    auto Z=[&](int j){ return even[2*j+1] || odd[2*j+1]; };
    auto B=[&](int j){ return (j/i)%2 && !Z(j); };
    auto reset=[&](int j){ return P(j) || (B(j-1) && !B(j-2)); };
    assert(2*stop+1<int(even.size()));
    Forecast out;
    std::vector<Need> q(i);
    for(int j=2*i+1;j<=stop;j++){
        int h=B(j-1)?2:1;
        auto x=q[j%i],w=q[(j-h)%i];
        Need m;
        if(reset(j))m.zero=0;
        else {
            m.zero=std::min(x.one,w.one+h);
            m.one=std::min(12,std::max(x.zero,w.zero+h));
        }
        assert(m.one==12 || m.zero==12);
        q[j%i]=m;
        if(j>i*T && j%2==0) {
            out.thin+=m.one<=1?'1':m.zero<=1?'0':'?';
            out.wider+=m.one<=11?'1':m.zero<=11?'0':'?';
        }
    }
    // Repeat using only the four positions j,j-1,j-2,j-3 at each
    // quotient. Check the two-column criterion independently for 1.
    for(int r=1;r<k;r++){
        bool no=false,yes=false,lastOdd=false;
        for(int t=2;t<=T;t++){
            int j=t*i+2*r;
            bool a=reset(j)||yes;
            bool b=!reset(j) && !B(j-1) && reset(j-1) && no;
            no=a; yes=b;
            if(t%2 && !Z(j-1) && Z(j-2))lastOdd=true;
            if(t%2==0 && !P(j-1))lastOdd=false;
        }
        assert(yes==lastOdd);
        assert(!(yes&&no));
        assert(out.thin[r-1]==(yes?'1':no?'0':'?'));
    }
    return out;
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
    Forecast forecasts;
    std::puts("# k changes budget1 budget11 F");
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
                for(auto q:{&forecasts.thin,&forecasts.wider}){
                    assert(int(q->size())==k-1);
                    assert((*q)[r-1]=='?' || (*q)[r-1]==c);
                }
            }
            std::printf("%d %d %s %s %s\n",k,changes,forecasts.thin.c_str(),
                   forecasts.wider.c_str(),word.c_str());
            if(k%10==0)std::fflush(stdout);
        }
        unit.save(a); twoOnes.save(a); seed.save(a);
    }
}
