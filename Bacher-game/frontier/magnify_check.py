"""Literal cross-check for BCert.Magnify.criterion. Requires Python 3.9+."""
from functools import lru_cache
from itertools import combinations


def children(piles):
    # Keep i. Decrease j and discard that pile if it reaches zero.
    for i, j in combinations(range(len(piles)), 2):
        nxt = list(piles)
        nxt[j] -= nxt[i]
        if nxt[j] == 0:
            nxt.pop(j)
        yield tuple(sorted(nxt))


@lru_cache(None)
def losing(piles):
    return not any(losing(child) for child in children(piles))


def tests(piles):
    return {s: losing(s)
            for size in range(1, len(piles) + 1)
            for s in combinations(piles, size)}


def main():
    assert all(tests((2, 4, 9)).values())
    for x in range(1, 21):
        piles = (1, 2*x, 4*x, 9*x)
        values = tests(piles)
        assert len(values) == 15
        assert all(values.values()) == (x in (2, 4))
        assert all(v for s, v in values.items() if 1 not in s)
        if x % 2 == 0:
            assert all(v for s, v in values.items() if s != piles)
            if x >= 6:
                target = (1, 2*x, 4*x, 7*x)
                assert target in children(piles)
                assert losing(target)
                assert not values[piles]
        else:
            assert not values[1, 9*x]
    print("Checked the original 7 tests and all 15 tests per scale x = 1,...,20.")
    print("Successful scales: 2, 4. Checked the stated winning move at 6,8,...,20.")


if __name__ == "__main__":
    main()
