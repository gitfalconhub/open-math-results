"""Independent finite cross-check of RayExact and RayClock19.

Run with Python 3.9+ and assertions enabled. This computes game positions
directly, with no imports from either certificate generator. The Lean proofs
supply all infinite claims.
"""

from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re


@lru_cache(None)
def losing(state):
    # Nondecreasing positive entries. Each i > j is one legal move.
    for i, x in enumerate(state):
        for y in state[:i]:
            rest = state[:i] + state[i+1:]
            child = tuple(sorted(rest + (x-y,))) if x != y else rest
            if losing(child):
                return False
    return True


def game(*piles):
    return losing(tuple(sorted(piles)))


def accepted(n):
    return all(game(*s) for k in range(1, 4)
               for s in combinations((14, 19, n), k))


def read_row(source, key):
    row = source.split("def mark" + key, 1)[1].split("\n\n", 1)[0]
    start = int(re.search(r"if n<(\d+) then", row).group(1))
    prefix, cycle = (int(h, 16) for h in re.findall(r"0x[0-9a-f]+", row))

    def value(n):
        return bool((prefix >> n if n < start else cycle >> (n % 160)) & 1)

    return value


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions before running this check")
    source = Path(__file__).with_name("RayWitness19.lean").read_text()
    x, y = (read_row(source, key) for key in ("514", "1419"))
    stop = 576
    assert game(14, 19)
    for n in range(1, stop + 1):
        assert game(4, 5, n) == (n == 4 or n % 8 >= 5)
        assert game(5, 9, n) == (n != 4 and n % 16 <= 4)
        assert game(5, 14, n) == x(n)
        assert game(14, 19, n) == y(n)
        if n > 19:
            assert accepted(n) == (game(14, n) and game(19, n) and y(n))
    for a in (14, 19):
        assert all(game(a, n) == game(a, n+2*a)
                   for n in range(1, stop+1-2*a))
    errors = [n for n in range(20, stop+1-160)
              if game(14, 19, n) != game(14, 19, n+160)]
    visible = [n for n in errors if game(14, n) and game(19, n)]
    assert errors[-1] == 397 and visible[-1] == 331
    assert [n for n in errors if n > 331] == [340, 354, 359, 378, 397]
    assert game(14, 19, 483) and not game(14, 19, 511)
    assert accepted(412)
    assert not game(14, 19, 412+80) and not game(14, 19, 412+32)

    # Large shifts are evaluated only after reducing to directly checked
    # representatives using the pair and triple periods proved in Lean.
    for q, reason in ((2, "triple"), (5, "triple"), (7, "14"), (19, "19")):
        n = 412 + 21280 // q
        failures = [str(a) for a in (14, 19)
                    if not game(a, 1 + (n-1) % (2*a))]
        if not game(14, 19, 398 + (n-398) % 160):
            failures.append("triple")
        assert failures == [reason]

    print("Direct moves: 2304 triple positions, 557 full tests, all matched.")
    print("Last triple discrepancy at shift 160 through n=416:", errors[-1])
    print("Last discrepancy surviving both pair tests:", visible[-1])
    print("Direct checks of 412, 483, 511 and four reduced shifts passed.")


if __name__ == "__main__":
    main()
