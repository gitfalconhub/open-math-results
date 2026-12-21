#!/usr/bin/env python3
"""Cross-check the doubled-pair period by direct legal moves, without the formula."""
from functools import lru_cache
from itertools import combinations

def options(t):
    for i, x in enumerate(t):
        for y in t[:i]:
            rem = (x-y,) if x>y else ()
            yield tuple(sorted(t[:i] + t[i+1:] + rem))

@lru_cache(None)
def p(t):
    return not any(p(q) for q in options(t))

def all_subsets(a, z):
    entries = sorted([a, 2*a, z])
    return len(set(entries)) == 3 and all(
        p(t) for k in (1, 2, 3) for t in combinations(entries, k)
    )

def main():
    count = 0
    for a in range(1, 21):
        values = [all_subsets(a, z) for z in range(1, 8*a+1)]
        block = values[:4*a]
        assert block == values[4*a:]
        assert block[-1]
        for d in range(1, 4*a):
            assert block != block[d:] + block[:d]
        for z in range(1, 6*a+1):
            base = p(tuple(sorted([a, 2*a, z])))
            pair = p(tuple(sorted([a, z])))
            assert p((a, 2*a, z+2*a)) == (pair and not base)
            count += 1
        if a in (1, 3, 5, 19):
            print(f"p={a}: added numbers in the first period", [i+1 for i, x in enumerate(block) if x])
    print("Verified the recurrence at", count, "inputs.")
    print("All fresh-extension tests and minimal periods pass through p=20.")

if __name__ == "__main__":
    main()
