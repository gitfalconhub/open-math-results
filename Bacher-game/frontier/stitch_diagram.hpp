// Decision diagrams of equal-length binary words. Nodes 0 and 1
// are respectively the empty language and the singleton empty word.
#include <unordered_map>
#include <array>
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cstdlib>
struct Dictionary {
 using Key=std::uint64_t;
 static Key key(int x,int y){return (Key(x)<<32)|Key(y);}
 std::vector<std::array<int,2>> child={{{0,0}},{{0,0}}};
 std::unordered_map<Key,int> index, cache;
 int merge(int x,int y){
   if(x==0 || y==0 || x==y)return x==0?y:x;
   if(y<x)std::swap(x,y);
   assert(x>1);
   Key k=key(x,y);
   auto o=cache.find(k);if(o!=cache.end())return o->second;
   const auto cx=child[x],cy=child[y];
   int a=merge(cx[0],cy[0]), b=merge(cx[1],cy[1]);
   int r=put(a,b);
   cache.emplace(k,r);
   return r;
 }
 int put(int x,int y){
   if(!x&&!y)return 0;
   assert(child.size()<250000);
   auto z=index.emplace(key(x,y),child.size());
   if(z.second)child.push_back({x,y});
   return z.first->second;
 }
 int free(int n){
   int empty=1,one=1;
   for(int j=0;j<n;j++){
     int both=put(empty,one);
     one=put(empty,0);
     empty=both;
   }
   return empty;
 }
 template<class A> bool has(int word,int length,const A&bit) const {
   for(int j=0;j<length;j++)word=child[word][bit(j)];
   return word==1;
 }
 int price(int x){
   std::vector<std::array<int,3>> d(child.size(),{0,0,0});
   std::vector<int> len(child.size(),0);
   for(unsigned j=2;j<child.size();++j){
     auto c=child[j];len[j]=1+len[c[0]?c[0]:c[1]];
     for(int p=0;p<3;p++) for(int b=0;b<2;++b)if(c[b]){
        assert(len[j]==1+len[c[b]]);
        bool take=len[j]%2==1;
        d[j][p]=std::max(d[j][p],d[c[b]][take?b:p]+int(take&&p<2&&p!=b));
     }
   }
   return d[x][2];
 }
};
template<class Bfun,class Zfun> struct Pass {
 const Dictionary& src;
 Dictionary& out;
 const Bfun& B;
 const Zfun& Z;
 int i,v,lower;
 std::vector<std::array<int,8>> memo;
 int map(int j,int node,int tag){
   if(node<2)return node;
   int& ret=memo[node][tag];
   if(ret)return ret;
   int ans[2]={0,0};
   int y=v+i+j;
   for(int u=0;u<=1;++u){
     int rest=src.child[node][u];if(!rest)continue;
     bool c=!B(v+j)&&!(tag&4)&&!u;
     bool e=!B(y)&&!(tag&3)&&!c;
     bool h=!Z(y)&&!(tag&1)&&!e;
     int next=map(j+1,rest,c*4+e*2+h);
     int b=lower?c:e;
     ans[b]=out.merge(ans[b],next);
   }
   return ret=out.put(ans[0],ans[1]);
 }
 int image(int old){
   memo.resize(src.child.size());
   int y=v+i,root=0;
   bool gap=!Z(y-2)&&!Z(y-1);
   assert(!gap||Z(y));
   for(int t=0;t<3;t++){
     bool l=t==1||(t==2&&gap),s=t==2;
     bool c=l&&!B(v-1),w=s&&!B(y-1)&&!c;
     bool empty=gap?s:Z(y-1)&&!w;
     bool h=!Z(y-1)&&!w;
     // At a double zero, only the empty flag matters as Z(y)=1.
     int tag=4*c+(!empty?(h?1:2):0);
     root=out.merge(root,map(0,old,tag));
   }
   return root;
 }
};
template<class A,class Bfun,class Zfun>
int test(int i,int a,int n,int initial,int time,const A&A0,const Bfun&B,const Zfun&Z,int& peak){
 int m=2*n+1;
 Dictionary d;
 int root=d.free(m);
 for(int t=initial+1;t<=time;++t){
   int v=2*i*t+2*a;
   Dictionary out;
   Pass<Bfun,Zfun> op{d,out,B,Z,i,v,t==time,{}};
   root=op.image(root);
   assert(out.has(root,m,[&](int j){return A0(v+j+(t==time?0:i));}));
   peak=std::max(peak,int(out.child.size()));
   d=std::move(out);
 }
 return d.price(root);
}
