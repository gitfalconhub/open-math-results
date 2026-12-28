// Second implementation of the finite row check, using E, H and D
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
        if(i%2==0) {
            const int start=i*(i+2);
            std::printf("%d ",i/2);
            for(int j=start;j<start+2*i;j+=2) {
                if (j<start+i) assert(e[j]!=e[j+i]);
                std::putchar('0'+e[j]);
            }
            std::putchar('\n');
        }
        prevE.swap(e); prevH.swap(h); prevD.swap(d);
    }
}
