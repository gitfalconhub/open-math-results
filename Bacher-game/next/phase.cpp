// Direct legal moves. No outcome shortcuts, parity assumptions or generation by residue.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <cstdint>
using State = std::array<int,4>;
constexpr int I = 80;
constexpr int T(int i){return (5*i*i + 9*i - 4)/2;}
constexpr int A = 2*I+1, B = 2*(T(I)+4*I)+1;
std::vector<uint8_t> table(2*3*(A+1)*(B+1),255);
unsigned index4(State s){return ((s[0]*3+s[1])*(A+1)+s[2])*(B+1)+s[3];}
int count = 0;
void compute(State s){
  int val=1;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++){
    if(!s[j])continue;
    auto t=s;
    t[i]-=t[j];
    std::sort(t.begin(),t.end());
    auto outcome=table.at(index4(t));
    if(outcome>1)throw std::runtime_error("Missing child");
    if(outcome)val=0;
  }
  table.at(index4(s))=val;
  count++;
}
bool P(int a,int b){return table.at(index4({1,2,a,b}));}
void claim(bool h,int i,int j,const char* what){
  if(!h){std::cerr<<what<<" at "<<i<<","<<j<<"\n";throw std::runtime_error("Failed");}
}
int main(){
  for(int a=0;a<=1;a++)for(int b=a;b<=2;b++)
    for(int c=b;c<=A;c++)for(int e=std::max(1,c);e<=B;e++)compute({a,b,c,e});
  int tests=0, periods=0;
  for(int a=1;a<=A;a++)for(int b=a;b<=B;b++){
    int odd=a%2?a:b, even=a%2?b:a;
    claim(table.at(index4({1,1,a,b}))==((a%2!=b%2)&&(odd/even)%2==0),a,b,"two ones");
  }
  for(int b=5;b<=B;b++)claim(P(4,b)==(b%8==0||b%8==5),4,b,"prefix 124");
  for(int i=1;i<=I;i++){
    int sum=0;
    if(i%2==0){
      int j=(T(i)+2*i-1)/(2*i)*(2*i);
      bool g=P(2*i,2*j);
      int last=0, countEarly=0;
      for(int r=2*i;r<j;r+=2*i){
        if(P(2*i,2*r))countEarly++;
        if(P(2*i,2*r)!=g)last=2*r;
      }
      std::cout<<2*i<<" phase "<<g<<" last exceptional "<<last<<" early true "<<countEarly<<"\n";
    }
    for(int j=T(i);j<=B/2;j++){
      bool e=P(2*i,2*j),d=P(2*i+1,2*j+1),h=P(2*i,2*j+1),z=P(2*i+1,2*j);
      claim(!z,i,j,"mixed");
      if(i%2)claim(!h && d==(j%2) && e==(j%2),i,j,"odd");
      else if(j%2)claim(!e&&!d&&!h,i,j,"even odd");
      else claim(e!=P(2*i,2*(j-i)) && h==((j/i)%2&&!e) && d!=h,i,j,"even even");
      if(j<T(i)+2*i)sum+=e+d+h+z;
      if(j+2*i<=B/2){
        for(int a=2*i;a<=2*i+1;a++)for(int b=2*j;b<=2*j+1;b++){
          claim(P(a,b)==P(a,b+4*i),i,j,"period");
          periods++;
        }
      }
      tests++;
    }
    claim(sum==(i%2?2*i:3*i/2),i,0,"density");
  }
  std::cout<<"PASS: "<<count<<" game positions, "<<tests<<" row tests, "<<periods<<" periodic comparisons; i=1.."<<I<<", b<="<<B<<"\n";
}
