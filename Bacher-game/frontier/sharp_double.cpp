// Generate a strategy search tree for all nonempty subsets of 19,38,73,146.
// An untrusted search. Lean verifies every reply from the legal move list.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using Key = std::array<int,4>;
constexpr Key seed{19,38,73,146};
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
void trace(int i) {
    if (seen[i]) return;
    if (reply[i]>=0) std::abort();
    seen[i] = 1;
    children(decode(i),[&](int j) {
        if (reply[j]<0) std::abort();
        trace(reply[j]);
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
        cost[i] = reply[i]<0 ? o : best;
    }
    for (int mask=1; mask<16; mask++) {
        Key z = seed;
        for (int i=0; i<4; i++) if (!(mask&(1<<i))) z[i] = 0;
        std::sort(z.begin(),z.end());
        trace(idx(z));
    }
    std::sort(order.begin(),order.end());
    for (int i : order) {
        auto a = decode(i);
        std::cout << a[0] << ' ' << a[1] << ' ' << a[2] << ' ' << a[3] << '\n';
    }
    std::cerr << order.size() << " certified-position candidates\n";
}
