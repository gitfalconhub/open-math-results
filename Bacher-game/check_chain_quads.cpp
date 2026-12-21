#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int xcap = std::atoi(argv[1]), ycap = std::atoi(argv[2]), zcap = std::atoi(argv[3]);
    if (xcap < 1 || xcap > ycap || ycap > zcap) return 2;
    // Companion piles 0 <= x <= y <= z with a permanent pile 1.
    // Zero is a vacant slot. Every move decreases one of the sorted coordinates.
    const int ny = ycap+1, nx = xcap+1;
    std::vector<uint8_t> losing(size_t(nx)*ny*(zcap+1));
    auto index = [&](int x, int y, int z) { return (size_t(z)*ny+y)*nx+x; };
    auto state = [&](int x, int y, int z) {
        if (x>y) std::swap(x,y);
        if (y>z) std::swap(y,z);
        if (x>y) std::swap(x,y);
        return losing[index(x,y,z)] != 0;
    };
    long long positions=0, chains=0, firstWins=0;
    for (int z=0;z<=zcap;++z) {
        for (int y=0;y<=std::min(z,ycap);++y) {
            for (int x=0;x<=std::min(y,xcap);++x) {
                bool winning =
                    (x && state(x-1,y,z)) || (y && state(x,y-1,z)) ||
                    (z && state(x,y,z-1)) || (x && state(x,y-x,z)) ||
                    (x && state(x,y,z-x)) || (y && state(x,y,z-y));
                losing[index(x,y,z)] = !winning;
                ++positions;
                if (x && x%2==0 && y && y%(2*x)==0 && z && z%(2*y)==0) {
                    ++chains;
                    if (winning && firstWins++<5) {
                        std::cout << "Winning even-quotient chain: 1 " << x << ' ' << y << ' ' << z << '\n';
                    }
                }
            }
        }
    }
    for (int d=2; d<=xcap; d+=2) {
        int tests=0, firstx=0, firsty=0, firstz=0;
        for (int i=0;i<4;++i) for (int j=i+1;j<5;++j) for (int k=j+1;k<6;++k) {
            int x=d*(1<<i), y=d*(1<<j), z=d*(1<<k);
            if (x>xcap || y>ycap || z>zcap) continue;
            ++tests;
            if (!state(x,y,z) && !firstx) { firstx=x; firsty=y; firstz=z; }
        }
        std::cout << "STEP " << d << " TESTS " << tests << " FAILURE "
                  << firstx << " " << firsty << " " << firstz << '\n';
    }
    std::cout << positions << " positions; " << chains << " even-quotient chains; "
              << firstWins << " winning for first player\n";
}
