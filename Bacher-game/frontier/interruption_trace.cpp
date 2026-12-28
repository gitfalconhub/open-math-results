// Local interruption trace adapted from probe_rows.cpp at f6a20c5, using E, H and D
// from paired-rows.md. No direct game table or outcome file is read.
// Here a row of index i starts at column j=i. The left triangle is
// accessed using symmetry, apart from the intervening mixed parity case.
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Row = std::vector<unsigned char>;

int main(int argc, char** argv) {
    const int n=argc==2?std::atoi(argv[1]):40;
    if(n<1 || n>500) return 2;
    const int top=2*n, cap=top*(top+4);
    std::vector<Row> even(top+1), mixed(top+1);
    Row prevE(cap+1),prevH(cap+1),prevD(cap+1);
    for(int j=0;j<=cap;++j) prevE[j]=prevD[j]=!(j%2);
    even[0]=Row(prevE.begin(),prevE.begin()+top+1);
    mixed[0]=Row(top+1);
    for(int i=1;i<=top;++i) {
        Row e(cap+1),h(cap+1),d(cap+1);
        for(int j=i;j<=cap;++j) {
            // Moves on a pile using 1 or 2, then on the two free piles.
            bool unit=prevE[j] || (j>i && (e[j-1] || h[j-1]));
            bool diff=j<2*i ? even[j-i][2*i-j] : e[j-i];
            e[j]=!(unit || diff);
            h[j]=(j/i)%2 && !(prevD[j] || prevH[j] || h[j-1] || e[j]);
            bool cross=j<=2*i && (j==2*i ? h[i] : mixed[j-i][2*i-j]);
            d[j]=!(prevD[j] || (j>i && d[j-1]) || h[j] || cross);
        }
        even[i]=Row(e.begin()+i,e.begin()+top+1);
        mixed[i]=Row(h.begin()+i,h.begin()+top+1);

        if(i%2==0 && i>=6) {
            const int k=i/2;
            if (i==54) {
                assert(e[178] && prevE[180] && !h[179]);
                assert(e[233] && e[178]);  // a later interruption at time four
            }
            int previous=-1;
            for(int r=1; r<k; ++r) {
                int last=(e[i+2*r]?0:1),flag=0,tot=0;
                for(int t=2;t<=i+2;++t) {
                    const int j=t*i+2*r;
                    int mask=prevE[j]+2*e[j-1]+4*h[j-1];
                    if(mask) {last=t; flag=mask; ++tot;}
                    assert(e[j]==((t-last)%2));
                }
                const int j=i*(i+2)+2*r;
                assert(e[j]==(last%2));
                if(r>1 && previous<last && previous%2!=last%2 && last>=2) {
                    assert(flag==((last%2)?4:1));
                    if(last%2==0 && last<i+2) assert(h[i*(last+1)+2*(r-1)]);
                }
                if(r>1 && previous>last && previous>=2) {
                    const int a=previous, b=last, left=i*a+2*(r-1);
                    assert((a==b+1 && e[i*b+2*r-1])
                           || (prevE[left+1] && !prevE[left])
                           || (a%2 && h[left] && !h[left-1]));
                    if(a>=b+2 && !(a%2)) {
                        assert(!prevE[left] && e[left-1] && !h[left-1]);
                    }
                }
                previous=last;
                std::printf("%d %d %d %d %d %d\n",k,r,last,flag,tot,(int)e[j]);
            }
        }
        prevE.swap(e); prevH.swap(h); prevD.swap(d);
    }
}
