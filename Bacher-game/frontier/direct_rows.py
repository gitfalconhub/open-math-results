"""Small cross-check from the original moves, independent of the paired recurrences."""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def second(pos):
    for j, y in enumerate(pos):
        for i in range(j):
            x = pos[i]
            after = pos[:j] + pos[j+1:]
            if y > x:
                after = tuple(sorted(after + (y-x,)))
            if second(after):
                return False
    return True


def good(items):
    return all(second(t) for k in range(1, len(items)+1) for t in combinations(items, k))


def T(i):
    return (i+i%2)**2 + i + 1


def row(a, b):
    return second(tuple(sorted((1, 2, a, b))))


def phase(i, j):
    e = row(2*i, 2*j)
    d = row(2*i+1, 2*j+1)
    h = row(2*i, 2*j+1)
    if row(2*i+1, 2*j):
        return False
    if i%2:
        return e == d == bool(j%2) and not h
    if j%2:
        return not (e or d or h)
    return (e != row(2*i, 2*(j-i)) and d != h
            and h == (j//i%2 == 1 and not e))


def check():
    tests = 0
    for i in range(1, 13):
        top = T(i) + 4*i
        last = max((j for j in range(i+1, top) if not phase(i, j)), default=i)
        assert last < T(i)
        for a in (2*i, 2*i+1):
            for b in range(2*T(i), 2*top):
                assert row(a, b+4*i) == row(a, b)
                tests += 1
        print('row', i, 'last exception or row index', last, 'sufficient start', T(i))
    print('four-pile comparisons', tests)
    for p in range(1, 7):
        start = (T(2*p)+1)//2
        for q in range(start, start+3*p):
            items = (1, 2, 4*p, 4*q)
            tests_a = second((p, q))
            tests_b = second(items)
            assert good(items) == (tests_a and tests_b)
            assert good((1, 2, 4*p, 4*(q+p))) == (not tests_a and not tests_b)
            assert good((1, 2, 4*p, 4*(q+2*p))) == good(items)
        print('p', p, 'admissible q residues', sorted(q%(2*p) for q in range(
            start, start+2*p) if good((1, 2, 4*p, 4*q))))
    print('distinct positions', second.cache_info().currsize)


if __name__ == '__main__':
    check()
