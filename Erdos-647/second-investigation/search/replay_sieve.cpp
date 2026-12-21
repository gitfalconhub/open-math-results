// Independent sieve for all eight shifts. Emit the surviving offsets as ASCII.
// Finds forbidden classes by evaluating actual primitive cofactors at every
// residue modulo each prime. No modular inverses or Python search code are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
struct Strike { unsigned p, residue; };

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const U first = std::strtoull(argv[1], nullptr, 10);
    const U stop = first + std::strtoull(argv[2], nullptr, 10);
    Wide wheel = 720;
    for (unsigned p : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}) wheel *= p;
    std::vector<Strike> strikes;
    for (unsigned p=2; p<=10009; ++p) {
        bool prime=true;
        for (unsigned d=2; d*d<=p; ++d) {
            if (p%d==0) { prime=false; break; }
        }
        if (!prime) continue;
        // Small primes dividing the wheel were excluded by the Python sieve. Their
        // omission also follows directly here since every coefficient is 0 modulo p.
        for (unsigned k : {1,2,3,4,5,6,8,9}) {
            const unsigned coeff = static_cast<unsigned>((wheel/k)%p);
            for (unsigned r=0;r<p;++r) {
                if ((coeff*(2*r+1))%p == 1) strikes.push_back({p,r});
            }
        }
    }
    constexpr unsigned cap=819200;
    std::ios::sync_with_stdio(false);
    std::vector<unsigned char> ok(cap);
    for (U start=first;start<stop;start+=cap) {
        const auto size=static_cast<unsigned>(std::min<U>(cap,stop-start));
        std::fill_n(ok.begin(),size,1);
        for (const auto& s : strikes) {
            const unsigned pos=(s.residue+s.p-start%s.p)%s.p;
            for (unsigned j=pos;j<size;j+=s.p) ok[j]=0;
        }
        for (unsigned j=0;j<size;++j) if (ok[j]) std::cout << start+j << '\n';
    }
}
