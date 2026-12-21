#include "box.hpp"
#include <iostream>
#include <string>

template<std::size_t N>
int check(char** arguments) {
    typename LabeledBox<N>::Position bounds{}, query{};
    for (std::size_t i = 0; i < N; ++i) bounds[i] = std::stoi(arguments[i]);
    LabeledBox<N> box(bounds);
    while (std::cin >> query[0]) {
        for (std::size_t i = 1; i < N; ++i) {
            if (!(std::cin >> query[i])) return 2;
        }
        std::cout << (box.wins(query) ? 'N' : 'P') << '\n';
    }
    return 0;
}

int main(int argc, char** argv) {
    switch (argc - 1) {
        case 1: return check<1>(argv + 1);
        case 2: return check<2>(argv + 1);
        case 3: return check<3>(argv + 1);
        case 4: return check<4>(argv + 1);
        case 5: return check<5>(argv + 1);
        case 6: return check<6>(argv + 1);
        case 7: return check<7>(argv + 1);
        default: return 2;
    }
}
