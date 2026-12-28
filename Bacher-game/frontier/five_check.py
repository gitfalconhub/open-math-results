"""Literal move check independent of the Lean reply certificate.

Run from the frontier directory with python3 -B five_check.py.
"""
from functools import lru_cache
from itertools import combinations


def options(position):
    for i, j in combinations(range(len(position)), 2):
        difference = abs(position[i] - position[j])
        piles = [v for k, v in enumerate(position) if k != i and k != j]
        piles.append(min(position[i], position[j]))
        if difference:
            piles.append(difference)
        yield tuple(sorted(piles))


@lru_cache(None)
def second_wins(position):
    return not any(second_wins(q) for q in options(position))


def verify():
    for x in (2, 4, 6, 8):
        pos = (1, x, 2*x, 4*x, 8*x)
        successes = sum(second_wins(sub) for n in range(1, 5)
                        for sub in combinations(pos, n))
        moves = [q for q in options(pos) if second_wins(q)]
        if successes != 30 or second_wins(pos) != (x != 8):
            raise ValueError(pos)
        expected = [(1, 8, 16, 32, 48)] if x == 8 else []
        if moves != expected:
            raise ValueError(moves)
        print(pos, "proper P", successes, "full", "P" if not moves else "N",
              "winning destinations", moves)


if __name__ == "__main__":
    verify()
