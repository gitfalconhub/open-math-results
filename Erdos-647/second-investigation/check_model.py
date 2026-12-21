"""Exact finite illustration of the residue model in the rarity proof."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

PRIMES = (5, 7, 11, 13)
COLORS = (1, 2, 3, 4)
THRESHOLDS = (2, 1, 2, 1)
PERIOD = prod(PRIMES)


def residue_mask(n):
    counts = Counter(n % p for p in PRIMES)
    return sum(1 << i for i, k in enumerate(COLORS)
               if counts[k] >= THRESHOLDS[i])


def model_histogram():
    histogram = Counter()
    for marks in product((0, *COLORS), repeat=len(PRIMES)):
        weight = prod(p - len(COLORS) if mark == 0 else 1
                      for p, mark in zip(PRIMES, marks))
        counts = Counter(marks)
        mask = sum(1 << i for i, k in enumerate(COLORS)
                   if counts[k] >= THRESHOLDS[i])
        histogram[mask] += weight
    return histogram


def verify_model(hist):
    assert sum(hist.values()) == PERIOD
    for step, start in [(1, 33), (2, 10**24 + 3), (6, 10**39 + 5)]:
        actual = Counter(residue_mask(start + step*i) for i in range(PERIOD))
        assert actual == hist

    def probability(predicate):
        return Fraction(sum(v for mask, v in hist.items() if predicate(mask)),
                        PERIOD)

    marginals = [probability(lambda mask: mask & (1 << i))
                 for i in range(len(COLORS))]
    for size in range(1, len(COLORS) + 1):
        for group in combinations(range(len(COLORS)), size):
            selected = sum(1 << i for i in group)
            assert probability(lambda m: (m & selected) == selected) <= prod(
                marginals[i] for i in group)
            assert probability(lambda m: (m & selected) == 0) <= prod(
                1 - marginals[i] for i in group)

    p_zero = Fraction(hist[0], PERIOD)
    partial = Fraction(0)
    for degree in range(len(COLORS) + 1):
        moment = Fraction(sum(v * comb(bin(mask).count("1"), degree)
                              for mask, v in hist.items()), PERIOD)
        partial += (-1)**degree * moment
        if degree % 2 == 0:
            assert partial >= p_zero
        else:
            assert partial <= p_zero
    assert partial == p_zero


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's optimization flag.")
    data = model_histogram()
    verify_model(data)
    print(f"All {PERIOD} residues agree on each of three progressions.")
    print("Every subset passed both dependence inequalities and "
          "every inclusion-exclusion truncation passed.")
