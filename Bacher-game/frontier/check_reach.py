"""Independent small checks of the seven-twentieths argument.
Run alongside the three Reach certificates, check_extra.py and check_apart.py.
The local replay follows check_third.py.
"""
from itertools import product
from math import factorial, gcd

from check_apart import concrete, inputs
from check_extra import read, pins_for


# Right endpoint used in the physical surface translation and its coordinate.
ANCHORS = {143: (143, 46), 135: (147, 56), 139: (147, 50)}


def arithmetic(pins, case):
    start, origin = ANCHORS[case]
    cases = 0
    for endpoint in (187, 307, 427):
        for multiple in (1, 7):
            x = multiple * 2 * factorial(6*(endpoint+13)) - 1
            k = 60*x + 59
            q = k//3
            assert k % 360 == 359 and k > 3*endpoint + 100
            shift = (origin - 22)//2
            for r in range(start, endpoint-31+shift, 120):
                anchor = r - shift
                assert 35 <= anchor and anchor + 32 <= endpoint
                for a, t, z, bit in pins:
                    assert (a, t) in ((0,0),(2,0),(4,0),(6,3),(8,4),(10,4))
                    assert 2 <= z <= 64 and z % 2 == 0
                    d = a//2 + 1
                    K = k - d + 1
                    n, rem = divmod(K, d)
                    assert rem == 0 and n % 2 == 1
                    column = (2*q+1-t)*2*k + 2*(anchor+1) + z - 24
                    assert column % 2 == 0
                    quotient, pos = divmod(column//2, K)
                    u, rem = divmod(pos, d)
                    assert rem == 0 and 0 < u < n
                    assert bit == int((u+quotient) % 2 == 0)
                    _, c = divmod(3*u, n)
                    assert c > 3 and (n+1) % (2*c) == 0
                    inverse = 3 * (n+1) // c
                    assert 0 < inverse < n and inverse % 2 == 0
                    assert u*inverse % n == 1
                    if d >= 3:
                        assert 13 <= c <= endpoint + 10
                        for g in range(1, 7):
                            v = d*(c+3)-3*g
                            assert 0 < v <= 6*(endpoint+13) and gcd(v, n) == 1
                    cases += 1
    return cases


def check(case):
    name = 'Reach' + str(case)
    start, origin = ANCHORS[case]
    atoms, rows, steps = read(name)
    pins = pins_for(name)
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(atoms) == len(ids)
    table = [(ids[0, a, t, z] ^ (1-bit),) for a, t, z, bit in pins]

    def u(s):
        return ids[0, 0, 3, origin + 2*(s-start)]

    singles = {143: (142,), 135: (134, 144, 146),
               139: (136, 138, 144, 145, 146, 152)}
    table.extend((u(s) ^ 1,) for s in singles[case])
    if case != 143:
        b = 140 if case == 135 else 132
        table.append((u(b) ^ 1, u(b+1), u(b+2) ^ 1))
    local, cells = inputs(atoms, [line for line in rows if line[0] < 20])
    formulas = iter(local)
    db = []
    seen = set()
    for line in rows:
        if line[0] < 20:
            clause = next(formulas)
        else:
            j = line[0]-20
            assert 0 <= j < len(table) and line[1:] == table[j]
            seen.add(j)
            clause = table[j]
        db.append(clause)
    assert len(seen) == len(table)
    checks = 0
    for b in (72, 74, 100, 132, 252, 520, 1000):
        for eta in (2, 4):
            last = (3*b-eta)//2-b-18
            for s in sorted({18, (last+18)//2, last}):
                if 18 <= s <= last:
                    concrete(cells, b, eta, s)
                    checks += 1
    reasons = 0
    for row in steps:
        k = row[0]
        goal, hints = row[1:k+1], row[k+1:]
        assert hints and all(0 <= j < len(db) for j in hints)
        assert all(0 <= j < 2*len(atoms) for j in goal)
        denied = set(goal)
        assert len(denied) == k and not any((j ^ 1) in denied for j in goal)
        for j in hints[:-1]:
            left = set(db[j])-denied
            assert len(left) == 1 and (next(iter(left)) ^ 1) not in denied
            denied.add(left.pop() ^ 1)
        assert not set(db[hints[-1]])-denied
        reasons += len(hints)
        db.append(goal)
    assert steps and db[-1] == ()
    print(name, len(atoms), "atoms,", len(rows), "premises,", len(steps),
          "derived clauses,", reasons, "reasons. Final clause empty.")
    print(len(cells), "local rule instances,", checks, "geometries,",
          arithmetic(pins, case), "arithmetic checks.")


def masks(start, n, odds):
    for flags in product((0, 1), repeat=n):
        if not flags[0] or any(not (x or y) for x, y in zip(flags, flags[1:])):
            continue
        p = dict(zip(range(start+4, start+4*n+1, 4), flags))
        if any(p[i] for i in odds):
            yield p


def count():
    # Cover the 80-edge prefix using the alternatives from MoreCount.
    best = 80
    right = list(masks(99, 8, (115,123)))
    for w in masks(51, 12, (75,83)):
        if not w[79]:
            continue
        west = 2*sum(w.values())
        if not (w[75] or w[87]):
            if not w[83]:
                continue
            west += 2
        for e in right:
            east = 2*sum(e.values())
            if not (w[91] or w[99]):
                if not e[107]:
                    continue
                if not e[111]:
                    east += 2
            best = min(best, west+east)
    assert best == 26

    # Entries are numbers of changes in each four-edge interval.
    middle = min(sum(v) for v in product((0,2,4), repeat=6)
                 for a,b,c,d,e,f in [v]
                 if (a or b) and c and e and f
                 and (a or d or c == 4)
                 and (b or d or f == 4 or a == 4))
    last = min(sum(v) for v in product((0,2,4), repeat=4)
               for a,b,c,d in [v]
               if (a or b) and c and ((a and b) or c == 4 or d))
    assert (middle, last) == (10, 6)
    print("Three minima", best, middle, last, "total", best+middle+last)
    # Check all phases of the trimming identity for arbitrary intervals.
    for a in range(120):
        b = 51+120*((a+68)//120)
        for n in range(119,239):
            m = (a+n-b)//120
            assert a <= b and b+120*m <= a+n and n-120*m <= 238
            assert 7*n <= 20*42*m+1666


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for case in ANCHORS:
        check(case)
    count()
