"""Independent exponent knapsack with Pareto pruning. Check all gcd-class extrema.

Usage: python3 verify_frontiers.py LIMIT table.csv
"""

import csv
from math import isqrt
import sys


def frontier(states, prime, first, last, limit):
    """Append every allowed power. Keep each cost that sets a new reward record."""
    options = []
    power = prime**first
    exponent = first
    while power <= limit and (last is None or exponent <= last):
        options.append((power, exponent + 1))
        power *= prime
        exponent += 1

    candidates = []
    for factor, reward in options:
        cutoff = limit // factor
        for n, tau in states:
            if n > cutoff:
                break
            candidates.append((n * factor, tau * reward))
    candidates.sort()
    selected = []
    high = 0
    for n, tau in candidates:
        if tau > high:
            selected.append((n, tau))
            high = tau
    return selected


def verify(limit, path):
    tail = [(1, 1)]
    smallest_product = 1
    p = 14
    while smallest_product <= limit:
        p += 1
        if any(p % t == 0 for t in range(2, isqrt(p) + 1)):
            continue
        smallest_product *= p
        tail = frontier(tail, p, 0, None, limit)

    with open(path, newline="") as stream:
        table = {int(r["gcd"]): (int(r["least_extremizer"]), int(r["max_tau"]))
                 for r in csv.DictReader(stream)}
    assert set(table) == {d for d in range(1, 360361) if 360360 % d == 0}
    for d, claimed in table.items():
        states = tail
        todo, period = d, 360360
        for p in (2, 3, 5, 7, 11, 13):
            lo = cap = 0
            while period % p == 0:
                cap += 1
                period //= p
            while todo % p == 0:
                lo += 1
                todo //= p
            states = frontier(states, p, lo, lo if lo < cap else None, limit)
        actual = states[-1] if states else (0, 0)
        if actual != claimed:
            raise ValueError((d, actual, claimed))
    print(f"All {len(table)} maximum divisor counts and least extremizers matched at X={limit}.")


if __name__ == "__main__":
    verify(int(sys.argv[1]), sys.argv[2])
