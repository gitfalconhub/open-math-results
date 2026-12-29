// Recompute the paired recurrence separately from the full legal-move
// checker. Bits 1, 2, 4 encode E, H, D. No compressed labels are used.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#ifdef NDEBUG
#error This checker needs assertions.
#endif
using Byte=unsigned char;
using Row=std::vector<Byte>;
static int score(const std::string& s,int a,int n){
    int t=0;
    for(int j=a;j<a+n;++j)t+=s[j]!=s[j-1];
    return t;
}
int main(int argc,char**argv) {
    int n=argc>=2?std::atoi(argv[1]):92;
    if(n<5||n>3600)return 2;
    int B=4*n*((n+2)/3+1)+2*n;
    Row old(B+1),cur(B+1);
    std::vector<Row> tri(2*n+1);
    for(int j=1;j<=B;++j)old[j]=(j%2?5:0);
    tri[1].assign(old.begin(),old.begin()+2*n+1);
    for(int i=2;i<=2*n;++i){
       int e=(i%2)&&!(old[i]&1);
       int h=!e&&!(old[i]&6);
       int d=!h&&!(old[i]&4);
       cur[i]=Byte(e+2*h+4*d);
       auto set=[&](int j, int x,bool open){
           const int z=old[j];
           e=!(z&1)&&!e&&!h&&!(x&1);
           h=open&&!(z&6)&&!h&&!e;
           d=!(z&4)&&!d&&!h&&!(x&2);
           cur[j]=Byte(e+2*h+4*d);
       };
       for(int j=i+1;j<2*i;++j)set(j,tri[j-i][i],true);
       set(2*i,cur[i],false);
       for(int base=2*i;base<=B;base+=i){
           bool open=(base/i)%2;
           int end=std::min(B+1,base+i);
           for(int j=base+(base==2*i);j<end;++j)set(j,cur[j-i]&1,open);
       }
       tri[i].assign(cur.begin(),cur.begin()+2*n+1);
       if(i%2==0&&i>=10){
           int k=i/2,T=(k+2)/3+1;
           for(int t:{k/3-1,T}){
               if(t<=0)continue;
               std::string word;
               for(int a=1;a<k;++a)word+=char('0'+(cur[2*i*t+2*a]&1));
               int left=k>91?score(word,51,20):-1;
               int right=k>91?score(word,71,20):-1;
               std::printf("%d %d %d %d %s\n",k,t,left,right,word.c_str());
           }
       }
       cur.swap(old);
    }
}
