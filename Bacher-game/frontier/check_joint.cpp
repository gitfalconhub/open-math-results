// Independent verifier. Keep the three fixed coordinates in labeled slots
// throughout. Only the last two coordinates are interchanged by symmetry.
// The value zero denotes a deleted pile. All tied choices give the same
// multiset after deletion, so deleting either occurrence suffices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Core = std::array<int, 3>;
using Word = std::uint64_t;

class Exact {
    int k1, k2, high;
    std::vector<std::size_t> first;
    std::vector<Word> bits;
    std::size_t stride;

    std::size_t slot(Core s) const {
        return (s[0]*k1 + s[1])*k2 + s[2];
    }
    std::size_t offset(Core s, int x) const {
        return slot(s)*stride + first[x];
    }
    bool read(Core s, int x, int y) const {
        if (y < x) std::swap(x, y);
        return bits[offset(s, x) + (y-x)/64] >> ((y-x)%64) & 1;
    }
    bool lower(Core s, int x, int y, int z, int slot_i) const {
        // Reduce the larger of s[slot_i] and the chosen variable pile z.
        if (z >= s[slot_i]) {
            return read(s, x, z-s[slot_i]);
        }
        s[slot_i] -= z;
        return read(s, x, y);
    }
    void fill(Core s, int last) {
        Core same[3];
        int count=0;
        for (int i=0; i<3; ++i) if (s[i]) {
            for (int j=0; j<i; ++j) if (s[j]) {
                int p = s[i] >= s[j] ? i : j;
                auto t = s;
                t[p] = std::abs(s[i]-s[j]);
                same[count++] = t;
            }
        }
        for (int x=0; x<=last; ++x) {
            auto dest=offset(s,x);
            std::size_t dep[3];
            for(int i=0; i<count; ++i) dep[i]=offset(same[i], x);
            for(int y=x; y<=high; ++y) {
                auto j = (y-x)/64;
                Word q = Word(1) << ((y-x)%64);
                bool blocked=false;
                for(int i=0; i<count; ++i) blocked |= bool(bits[dep[i]+j] & q);
                if (blocked) continue;
                for (int i=0; i<3 && !blocked; ++i) if (s[i]) {
                    if (x && lower(s, y, x, x, i)) blocked=true;
                    if (y && lower(s, x, y, y, i)) blocked=true;
                }
                if (blocked || (x && read(s, x, y-x))) continue;
                bits[dest+j] |= q;
            }
        }
    }
public:
    Exact(Core bounds, int last, int top) :
        k1(bounds[1]+1), k2(bounds[2]+1), high(top), stride(0) {
        for(int x=0; x<=last; ++x) {
            first.push_back(stride);
            stride+=(high-x)/64+1;
        }
        bits.resize((slot(bounds)+1)*stride);
        for(int i=0; i<=bounds[0]; ++i)
            for(int j=0; j<=bounds[1]; ++j)
                for(int k=0; k<=bounds[2]; ++k)
                    fill({i,j,k},last);
    }
    bool losing(Core s,int x,int y) const {return read(s,x,y);}
};

int main() {
    {
        Exact e({3,4,24},3360,3360);
        for(int i=1;i<=70;++i)for(int j=i+1;j<=70;++j){
            int mask=0;
            for(int r=0;r<8;++r){
                if(!e.losing({(r&1)?3:0,(r&2)?4:0,(r&4)?24:0},48*i,48*j))
                    mask|=1<<r;
            }
            std::printf("%d %d %d\n",i,j,mask);
        }
    }
    {
        Exact e({3,4,48},768,2400);
        for (auto v : std::array<std::array<int,2>,4>{{{8,50},{10,24},{12,26},{16,34}}})
            if(e.losing({3,4,48},48*v[0],48*v[1])) return 1;
    }
    {
        Exact e({0,1,2},44,120);
        if(e.losing({0,1,2},24,116) || e.losing({0,1,2},44,120)) return 2;
    }
}
