#!/usr/bin/env python3
"""Direct checks for explicit prime starts in Bacher's subtraction game.

No inverse criterion or progression construction enters the verification.
Run with Python 3.9 or later. No third-party dependencies.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt

CASES = {
    2: (5, 23),
    4: (17, 349, 503, 811),
    6: (13, 137, 167, 787),
    8: (19, 179, 643),
    12: (29, 103, 887, 1571, 97369, 112361, 3483901, 435993499),
}


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def moves(u, v):
    # A quotient q compresses q forced subtractions. The last subtraction
    # of an exactly divisible stage is the equal-pile deletion.
    steps = 0
    while v:
        q, rem = divmod(u, v)
        steps += q
        u, v = v, rem
    return steps


def options(t):
    for i, x in enumerate(t):
        for y in t[:i]:
            diff = (x - y,) if x != y else ()
            yield tuple(sorted(t[:i] + t[i+1:] + diff))


@lru_cache(None)
def loses(t):
    return not any(loses(next_t) for next_t in options(t))


def main():
    for r, starts in CASES.items():
        assert all(u > 2*r and prime(u) for u in starts)
        classes = [u % (2*r) for u in starts]
        if r == 8:
            assert classes == [3, 3, 3]
        else:
            units = [a for a in range(2*r) if gcd(a, 2*r) == 1]
            assert sorted(classes) == units
        heaps = tuple(sorted(starts + tuple(r*u for u in starts)))
        assert len(set(heaps)) == 2*len(starts)
        steps = [moves(u, v) for u, v in combinations(heaps, 2)]
        assert all(s % 2 == 0 for s in steps)
        print(f"r={r:2d}  starts={len(starts)}  pairs={len(steps):3d}  longest={max(steps)}")
    # A sharp two-pile example may fail at larger cardinalities.
    small = (5, 10, 23, 46)
    assert all(loses(t) for t in combinations(small, 2))
    bad = [t for t in combinations(small, 3) if not loses(t)]
    assert bad == [(5, 10, 46)]
    assert [t for t in options(bad[0]) if loses(t)] == [(5, 10, 36)]
    assert loses(small)
    print("All six pairs and the complete four-pile position are P.")
    print("The triple (5, 10, 46) is N. Its only winning move is 46 -> 36.")


if __name__ == "__main__":
    main()
