// Generate refutations for all odd 17 <= p < q <= 73 except (19,73).
// An untrusted search. Lean verifies every reply from the legal move list.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using Key = std::array<int,4>;
constexpr Key seed{0,73,146,146};
constexpr size_t N = (seed[0]+1)*(seed[1]+1)*(seed[2]+1)*(seed[3]+1);

// The order on sorted tuples, padded on the left by zeroes, is topological.
int idx(Key z) {
    int i = 0;
    for (int j=3; j>=0; --j) i = i*(seed[j]+1)+z[j];
    return i;
}
Key decode(int i) {
    Key a;
    for (int j=0; j<4; ++j) {
        a[j] = i%(seed[j]+1);
        i /= seed[j]+1;
    }
    return a;
}
template<class F>
void children(Key a, F fn) {
    for (int i=0; i<4; i++) if (a[i]) {
        for (int j=i+1; j<4; j++) {
            Key b = a;
            b[j] -= b[i];
            std::sort(b.begin(),b.end());
            fn(idx(b));
        }
    }
}

std::vector<uint64_t> cost(N);
std::vector<int> reply(N,-1);
std::vector<int> order;
std::vector<unsigned char> seen(N);
constexpr int depth=2;
// Lean discharges these leaves directly by the anchored parity rules.
bool cut(Key s) {
    auto [a,b,c,d] = s;
    return (a==0 && b==1 && c%2==1 && d%2==1) ||
           (a==1 && b%2==1 && c%2==1 && d%2==0);
}
uint64_t fresh_cost(int i,int d) {
    if (seen[i]) return 0;
    if (!d || cut(decode(i))) return cost[i];
    uint64_t ans=1;
    children(decode(i),[&](int j){
        uint64_t best=cost[j];
        if (reply[j]<0) std::abort();
        if (!seen[reply[j]]) {
            children(decode(j),[&](int k){
                if (best && reply[k]<0) best=std::min(best,fresh_cost(k,d-1));
            });
            ans=std::min(uint64_t(1)<<60,ans+best);
        }
    });
    return ans;
}
void trace(int i) {
    if (seen[i]) return;
    if (reply[i]>=0) std::abort();
    seen[i] = 1;
    if (cut(decode(i))){order.push_back(i);return;}
    children(decode(i),[&](int j) {
        if (reply[j]<0) std::abort();
        int first = reply[j];
        uint64_t best=cost[first];
        if (!seen[first]) children(decode(j),[&](int k){
            if (best && reply[k]<0) {
                auto c=fresh_cost(k,depth);
                if (c<best) {first=k;best=c;}
            }
        });
        trace(first);
    });
    order.push_back(i);
}

int main() {
    // For each winning position keep one reply. A saturating tree size
    // heuristic favors small proofs and has no role in soundness.
    constexpr uint64_t cap = (uint64_t(1)<<60);
    for (int d=1; d<=seed[3]; d++)
    for (int c=0; c<=std::min(d,seed[2]); c++)
    for (int b=0; b<=std::min(c,seed[1]); b++)
    for (int a=0; a<=std::min(b,seed[0]); a++) {
        Key z = {a,b,c,d};
        int i = idx(z);
        uint64_t o=1, best=cap+1;
        children(z,[&](int j) {
            if (j>=i) std::abort();
            if (reply[j]<0) {
                if (cost[j]<best) {
                    best = cost[j];
                    reply[i] = j;
                }
            } else {
                o = std::min(cap,o+cost[j]);
            }
        });
        cost[i] = reply[i]<0 ? (cut(z)?1:o) : best;
    }
    for(int q=19;q<=73;q+=2) for(int p=17;p<q;p+=2){
        if(q==73 && p==19) continue;
        int best = -1;
        uint64_t bestCost = cap+1;
        for (Key t : {Key{0,0,p,q},Key{0,0,p,2*q},Key{0,0,2*p,q},Key{0,p,2*p,q},
             Key{0,p,2*p,2*q},Key{0,q,2*q,p},Key{0,q,2*q,2*p}}) {
            std::sort(t.begin(),t.end());
            int k = reply[idx(t)];
            if (k<0) continue;
            uint64_t c = seen[k]?0:cost[k];
            if (c<bestCost) { best=k; bestCost=c; }
        }
        if (best<0) std::abort();
        trace(best);
    }
    std::sort(order.begin(),order.end());
    for (int i : order) {
        auto a = decode(i);
        std::cout << a[0] << ' ' << a[1] << ' ' << a[2] << ' ' << a[3] << '\n';
    }
    std::cerr << order.size() << " certified-position candidates\n";
}
