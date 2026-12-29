"""Independent checks for the late creation bounds. Run beside LeftTable.lean.

The game oracle sorts piles and tries pairs of copies directly. It uses
neither a paired recurrence nor the quotient classification.
"""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import re


@lru_cache(None)
def losing(piles):
    for a, b in combinations(range(len(piles)), 2):
        rest = list(piles)
        v = rest.pop(b) - rest[a]
        if v:
            rest.append(v)
        if losing(tuple(sorted(rest))):
            return False
    return True


def game(x, y):
    return losing(tuple(sorted(v for v in (1, 2, x, y) if v)))


def check_table():
    text = Path(__file__).with_name("LeftTable.lean").read_text().split("def bit")[0]
    rows = {int(x): int(bits) for x, bits in re.findall(
        r"^  \| (\d+) => (\d+)$", text, re.M)}
    assert sorted(rows) == list(range(45))
    count = 0
    for x in range(45):
        for y in range(x, 506):
            assert game(x, y) == ((rows[x] >> y) & 1), (x, y)
            count += 1
    print("packed game entries", count)


def state(w, j):
    if w[j]:
        return 1
    return 2 if j and w[j-1] else 0


def counts(w):
    changes = flats = 0
    for j, (x, y) in enumerate(zip(w, w[1:])):
        changes += (x != y)
        flats += x == y and (x or j == 0 or not w[j-1])
    holes = sum(w[j-1] and not w[j] and w[j+1] for j in range(1, len(w)-1))
    assert 3*changes + 2*flats + state(w, 0) == (
        2*(len(w)-1) + 2*holes + state(w, len(w)-1))
    return changes, flats, holes


def check_words():
    words = 0
    for size in range(1, 16):
        for w in product([0, 1], repeat=size):
            counts(w)
            words += 1
    print("binary words", words)


def check_game():
    at = ((2, 1), (1, 2), (4, 1), (3, 2), (2, 3), (1, 4), (3, 0))
    windows = new = centers = 0
    for k in range(5, 23):
        i, T = 2*k, (k+2)//3 + 1

        def sample(t, r):
            return game(2*i, 2*(2*i*t + 2*r))

        def hollow(t, c):
            return sample(t, c-1) and not sample(t, c) and sample(t, c+1)

        def marks(t, r):
            y = (2*t+1)*i + 2*r
            for da, db in at:
                b, j = i-da, y-db
                if game(2*b+1, 2*j+1):
                    slot = b+j+5 - 2*i*(t+1)
                    assert slot in (2*r, 2*r+2)
                    yield slot//2

        # Keep ordinary recursive calls shallow by advancing in columns.
        for y in range(1, 4*(2*k*T+k)+1):
            for x in range(2, min(y, 4*k)+1):
                game(x, y)
        for c in range(2, k-T):
            if not hollow(T, c) or hollow(1, c):
                continue
            t = max(t for t in range(1, T) if not hollow(t, c))
            r = c-1 if not sample(t, c-1) else c+1 if not sample(t, c+1) else c
            assert sample(t, r) != sample(t+1, r)
            assert list(marks(t, r))
            centers += 1
        for a in range(1, k-T+1):
            for b in range(a, k-T+1):
                windows += 1
                old = {r for r in range(a+1, b) if hollow(1, r)}
                end = {r for r in range(a+1, b) if hollow(T, r)}
                slots = set()
                for t in range(1, T):
                    for r in range(a, b+1):
                        rise = sample(t+1, r) and not sample(t, r)
                        cut = (sample(t+1, r-1) and not sample(t+1, r)
                               and sample(t, r) and sample(t, r+1))
                        if rise or cut:
                            slots.update(marks(t, r))
                # Only slots from the interval's own sites are counted here.
                # This subset already contains every chosen witness.
                assert len(end-old) <= 2*len(slots)
                new += len(end-old)
                V, F, H = counts([sample(T, r) for r in range(a, b+1)])
                assert H == len(end)
                assert 3*V+2*F+2*len(old-end) <= 2*(b-a)+2*len(old)+4*len(slots)+2
        if k == 22:
            assert [sample(1, r) for r in [2, 3, 4]] == [0, 0, 1]
            assert [sample(2, r) for r in [2, 3, 4]] == [1, 0, 1]
    print("intervals", windows, "new centers with interval multiplicity", new,
          "distinct (row, center) pairs", centers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions.")
    check_table()
    check_words()
    check_game()
