"""Check a boundary obstruction by inclusion–exclusion with exact integers."""

from fractions import Fraction
from functools import lru_cache
from math import comb


@lru_cache(maxsize=None)
def surjections(labels, blocks):
    if blocks > labels:
        return 0
    return sum(
        (-1) ** (blocks - used) * comb(blocks, used) * used**labels
        for used in range(blocks + 1)
    )


def boundary_probability(labels, blocks, cut):
    split_count = sum(
        surjections(cut, before) * surjections(labels - cut, blocks - before)
        for before in range(1, min(cut + 1, blocks))
    )
    return Fraction(comb(labels, cut) * split_count, surjections(labels, blocks))


if __name__ == "__main__":
    for labels in (90, 180, 360, 540, 720, 900):
        cases = ((2 * labels // 17 - 1, 10), (labels // 9 - 1, 11),
                 (labels // 12, 14), (labels // 20, 22))
        for blocks, cut in cases:
            gap = boundary_probability(labels, blocks, cut) - boundary_probability(
                labels, blocks + 1, cut
            )
            if gap <= 0:
                raise ValueError(f"No obstruction at {(labels, blocks, cut)}")
            print(f"n={labels}, k={blocks}, s={cut}, probability gap {float(gap):.8g}")
