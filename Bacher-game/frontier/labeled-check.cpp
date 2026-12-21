// Direct replay for the full four-heap examples and small triple tests.
// A zero coordinate is absent. Equal piles remove the first chosen one.
// No sorting, symmetry reduction, certificate data or modular tests are used
// to evaluate the outcomes.
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Game {
    using Tuple = std::array<int,4>;
    Tuple bound, stride;
    std::vector<unsigned char> p;
    explicit Game(Tuple top): bound(top) {
        int count=1;
        for(int i=3;i>=0;--i){stride[i]=count; count*=bound[i]+1;}
        p.resize(count);
        for (int j=1;j<count;++j) {
            Tuple a{};
            for(int i=0;i<4;++i)a[i]=(j/stride[i])%(bound[i]+1);
            p[j]=1;
            for(int i=0;i<4;++i)for(int k=0;k<4;++k)
                if(i!=k && a[k]>0 && a[i]>=a[k] && p[j-a[k]*stride[i]])p[j]=0;
        }
    }
    bool test(Tuple a) const {
        int index=0;
        for(int i=0;i<4;++i){
            if(a[i]<0||a[i]>bound[i]) throw std::logic_error("outside box");
            index+=stride[i]*a[i];
        }
        if(!index)throw std::logic_error("empty");
        return p[index];
    }
    void checkAll() const {
        for(int mask=1;mask<16;++mask) {
            Tuple a{};
            for(int i=0;i<4;++i)if((mask>>i)&1)a[i]=bound[i];
            if(!test(a)) throw std::logic_error("failed subset");
        }
        for(int v:bound)std::cout<<v<<" ";
        std::cout<<"all 15 pass. Nonempty states "<<p.size()-1<<"\n";
    }
};

int main(){
    Game({19,38,73,146}).checkAll();
    Game({17,34,79,158}).checkAll();
    Game({23,46,97,194}).checkAll();
    Game ex({1,2,6,10});
    if(!ex.test({0,1,3,5})||ex.test({1,2,6,10})||!ex.test({1,2,6,9}))
        throw std::logic_error("doubling example");
    std::cout<<"(1,3,5) P, (1,2,6,10) N, (1,2,6,9) P\n";
    Game triples({0,2,99,24000});
    int checked=0;
    for(int b=1;b<=99;b+=2)for(int n=2*(b+1)*(b+1);n<=24000;++n){
        bool expected=n%4==(b%4==1?0:3);
        if(triples.test({0,2,b,n})!=expected)throw std::logic_error("triple");
        ++checked;
    }
    std::cout<<"Triple checks "<<checked<<"\n";
    Game four({0,4,273,20000});
    int exclusions=0,admissions=0;
    auto goodTriple=[&](int b,int x){
        return four.test({0,4,b,0}) && four.test({0,4,0,x}) &&
            four.test({0,0,b,x}) && four.test({0,4,b,x});
    };
    for(int b=1;b<273;b+=2)for(int x=12273;x<=20000;x+=2){
        if(goodTriple(b,x))throw std::logic_error("unexpected passing triple");
        ++exclusions;
    }
    for(int x=13649;x<=20000;x+=2184){
        if(!goodTriple(273,x))throw std::logic_error("failed progression");
        ++admissions;
    }
    std::cout<<"Odd third exclusions "<<exclusions<<", progression checks "<<admissions<<"\n";
}
