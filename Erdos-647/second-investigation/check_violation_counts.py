"""Exact small-scale statistics for the number of failed divisor tests."""

import argparse
from array import array
from collections import Counter
from math import log


def counts_and_mean(limit):
    tau = array("I", [0]) * (limit + 1)
    for divisor in range(1, limit + 1):
        for multiple in range(divisor, limit + 1, divisor):
            tau[multiple] += 1

    change = array("i", [0]) * (limit + 2)
    expected_total = 0
    for m in range(1, limit):
        last = min(limit, m + tau[m] - 3)
        if last > m:
            change[m + 1] += 1
            change[last + 1] -= 1
            expected_total += last - m
    running = total = 0
    histogram = Counter()
    for n in range(1, limit + 1):
        running += change[n]
        if n <= 512:
            direct = sum(m + tau[m] > n + 2 for m in range(1, n))
            assert direct == running
        if n > limit // 2:
            histogram[running] += 1
        total += running
    assert total == expected_total
    return histogram


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=100000)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("limit must be at least 2")
    hist = counts_and_mean(args.limit)
    size = sum(hist.values())
    mean = sum(v * c for v, c in hist.items()) / size
    print(f"{size} integers in ({args.limit // 2}, {args.limit}].")
    print(f"Mean number of violations: {mean:.4f}; log upper endpoint: {log(args.limit):.4f}.")
    variance = sum((value - mean) ** 2 * freq for value, freq in hist.items()) / size
    print(f"Population variance of the arithmetic count: {variance:.4f}.")
    for percent in (10, 50, 90):
        cum = 0
        for value, freq in sorted(hist.items()):
            cum += freq
            if cum * 100 >= percent * size:
                print(f"{percent}th percentile: {value}")
                break
