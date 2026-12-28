// Check the finite part between the linear and long-window bounds.
// c++ -std=c++17 -O3 chain_offsets.cpp -o chain-offsets
#include <cstdio>
#include <algorithm>
#include <cstdint>

int probe(int k, int m, int a) {
    int u=1;
    for (int j=2;j<=k;++j) {
        while(u<a && ((((m-k+j)*a-1)/((j-1)*a+u))%2!=0))
            ++u;
        if(u==a) return -j;
    }
    return u;
}
int main() {
 int failures=0;
 for(int k: {3,4}) {
    int64_t count=0,bad=0; int worst=0,mx_a=0,mx_m=0;
    int start=(k==3?7:8), step=(k==3?2:8),
        top=k*k*k*(2*k+1)*(2*k+1)+k-1;
    for(int m=start;m<=top;m+=step) {
      for(int a=1;2*a+2<m;++a) {
        if(6*m>a*a) continue;
        ++count;
        int u=probe(k,m,a);
        if(u<0){
            ++failures;
            if(++bad<10) std::printf("failure k=%d m=%d a=%d j=%d\n",k,m,a,-u);
        } else if(u>worst) {worst=u;mx_a=a;mx_m=m;}
      }
    }
    std::printf("k=%d count=%lld bad=%lld highest_offset=%d at a=%d m=%d\n", k,
        (long long)count,(long long)bad,worst,mx_a,mx_m);
 }
 return failures==0 ? 0 : 1;
}
