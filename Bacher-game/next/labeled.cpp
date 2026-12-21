// Independent check of the four remaining extensions by labeled piles.
#include "../other-seeds/box.hpp"
#include <iostream>
int main() {
  using Table=LabeledBox<5>;
  Table box({1,2,12,72,264});
  for(int x : {96,120,240,264}){
    Table::Position p{1,2,12,72,x};
    for(int mask=1;mask<32;mask++){
      auto q=p;
      for(int i=0;i<5;i++)if(!(mask&(1<<i))) q[i]=0;
      if(box.wins(q)!=(mask==31 && x!=96)) return 1;
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
      auto q=p;
      q[j]-=p[i];
      if(!box.wins(q)) std::cout<<x<<": "<<p[j]<<" -> "<<q[j]<<"\n";
    }
  }
  // Check every earlier addition directly against the period-144 proof.
  Table tail({1,2,12,72,553});
  for(int x=1;x<=553;x++) {
    if(x==1||x==2||x==12||x==72)continue;
    bool passes=true;
    for(int m=1;m<=31;m++){
      Table::Position q{1,2,12,72,x};
      for(int i=0;i<5;i++)if(!(m&(1<<i))) q[i]=0;
      if(tail.wins(q))passes=false;
    }
    if(passes!=(x==96))return 2;
  }
  std::cout<<"PASS: labeled subsets and all additions through 553.\n";
}
