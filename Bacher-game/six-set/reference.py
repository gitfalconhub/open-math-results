"""Plain recurrence, independent of word packing. Example: python3 reference.py 896."""
from functools import cache
from itertools import combinations
import sys

SEED = (1, 2, 4, 8, 16, 32)


@cache
def moves(position):
    children = set()
    for i, a in enumerate(position):
        for j, b in enumerate(position):
            if i == j or a < b:
                continue
            fresh = list(position)
            fresh.pop(i)
            if a > b:
                fresh.append(a - b)
            children.add(tuple(sorted(fresh)))
    return tuple(children)


@cache
def small(position):
    return not any(small(child) for child in moves(position))


def examine(limit):
    @cache
    def row(core):
        children = [row(c) for c in moves(core)]
        p = bytearray(limit + 1)
        floor = max(core)
        for x in range(1, min(limit, floor) + 1):
            p[x] = small(tuple(sorted((*core, x))))
        for x in range(floor + 1, limit + 1):
            p[x] = (not any(c[x] for c in children)
                    and not any(p[x - a] for a in core))
        return p

    for size in range(1, 7):
        cores = tuple(combinations(SEED, size))
        assert all(small(c) for c in cores)
        failures = [c for c in cores if not row(c)[limit]]
        print(f'size {size + 1}, {len(failures)} N: {failures}', flush=True)


if __name__ == '__main__':
    examine(int(sys.argv[1]))
