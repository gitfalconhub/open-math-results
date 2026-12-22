"""Small independent checks by legal moves on sorted multisets.
The proofs of the infinite statements are in the Lean files.
"""
from functools import lru_cache
from itertools import combinations
import sys

sys.setrecursionlimit(20000)


def moves(heaps):
    for i, j in combinations(range(len(heaps)), 2):
        child = list(heaps)
        diff = child.pop(j) - heaps[i]
        if diff:
            child.append(diff)
        yield tuple(sorted(child))


@lru_cache(None)
def loses(heaps):
    return not any(loses(q) for q in moves(heaps))


def p(*heaps):
    return loses(tuple(sorted(heaps)))


def good(a, d, x):
    # Deliberately include singletons and all three distinct pairs.
    return all(p(*q) for i in (1, 2, 3) for q in combinations((a, d, x), i))


def sample(a):
    d = 3*a + 1
    b = 2*a + 1
    period = 2*a*d
    end = 3*period + 3*d
    upper = [False] + [p(a, b, n) for n in range(1, end+1)]
    j = max([d] + [i for i in range(1, end+1) if upper[i] != bool(i % 2)])
    assert j + 2*period <= end
    adds = [False]*(d+1) + [good(a, d, n) for n in range(d+1, end+1)]
    for r in range(2, end//d+1):
        assert p(a, d, d*r) == (r % 2 == 0)
        assert adds[d*r] == (r % 2 == 0 and p(a, r))
    for x in range(j+1, j+period+1):
        assert adds[x] == adds[x+period]
        assert not adds[x] or x % 2 == 0
        yes = (x % 2 == 0 and p(d, x) == p(a, d, x))
        assert sum(adds[x+i*d] for i in range(2*a)) == ((a+1)//2 if yes else 0)
    # No proper divisor fixes this observed block by rotation.
    cycle = adds[j+1:j+period+1]
    for shift in range(1, period):
        if period % shift == 0:
            assert cycle != cycle[shift:] + cycle[:shift]
    print(f"{a:2} {d:3}   period {period:4}   normalized inputs through {end:4}   successes per observed cycle {sum(cycle):3}")
    loses.cache_clear()


if __name__ == "__main__":
    for a0 in (1, 3, 5, 7, 9):
        sample(a0)
    for d0, per, mask in [(4, 24, {0, 16}), (10, 60, {0, 18, 40, 58}),
                           (16, 96, {0, 4, 12, 36, 64, 76})]:
        for k in [1, 2, 3]:
            for x0 in range(d0+1, d0+per*2+1):
                assert good(3*k, d0*k, x0*k) == (x0 % per in mask)
        loses.cache_clear()
    print("All three exact small cases match two cycles on each of three scales.")
