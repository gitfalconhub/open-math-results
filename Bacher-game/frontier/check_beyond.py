"""Independent small checks of the eleven-thirtieths argument.
Run alongside the five Beyond certificates, check_extra.py and check_apart.py.
The local replay follows check_third.py.
"""
from itertools import product
from math import factorial, gcd

from check_apart import concrete, inputs
from check_extra import read, pins_for


# Right endpoint used in the physical surface translation and its coordinate.
ANCHORS = {63: (63,46), 67: (67,48), 71: (71,54), 75: (91,54), 91: (91,48)}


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
    name = 'Beyond' + str(case)
    start, origin = ANCHORS[case]
    atoms, rows, steps = read(name)
    pins = pins_for(name)
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(atoms) == len(ids)
    table = [(ids[0, a, t, z] ^ (1-bit),) for a, t, z, bit in pins]

    def u(s):
        return ids[0, 0, 3, origin + 2*(s-start)]

    singles = {63: (62,), 67: (56,58,64,65,66),
               71: (56,58,68,70), 75: (74,), 91: (82,88,90)}
    table.extend((u(s) ^ 1,) for s in singles[case])
    if case == 71:
        for b in (52,60,64):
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


def count():
    def possible():
        for x in product((0,2,4), repeat=5):
            if all(a or b for a,b in zip(x,x[1:])):
                yield x
    first = min(a+b+c+d+e for a,b,c,d,e in possible()
                if a and c and (b or d)
                and (b or e or a == 4 or c == 4 or d == 4))
    second = min(a+b+c+d+e for a,b,c,d,e in possible()
                 if a and b and (c or e))
    assert (first, second) == (8,8)
    print("Two minima", first, second, "total with 28 established changes", first+second+28)
    assert first+second+2+10+10+6 == 44


def trim():
    """Check worst losses on the finite residual lengths.

    At an offset below 21 use the coarse error 26. Otherwise use 8.
    Complete 120-edge blocks have nonpositive loss, so lengths modulo
    a block suffice once the first aligned site is reached.
    """
    def coarse(a, n):
        return max(0, (n-(8 if a >= 21 else 26)+3)//4)

    def left(b, n):
        a = b-n
        if n >= 72:
            return 26 + coarse(a, n-72)
        if b >= 171 and n >= 40:
            return 16 + coarse(a, n-40)
        if n >= 24:
            return 10 + coarse(a, n-24)
        return coarse(a, n)

    def right(n):
        for length, charge in ((104, 38), (80, 28), (40, 16), (20, 8), (0, 0)):
            if n >= length:
                return charge + coarse(51 + length, n-length)

    lmax = rmax = interior = 0
    # 0..50 plus one complete period of starting sites from 51 on.
    for a in range(171):
        b = 51+120*((a+68)//120)
        assert a <= b <= a+119
        if a == b:
            assert not left(b, 0)
        lmax = max(lmax, 11*(b-a)-30*left(b, b-a))
        for n in range(b-a):
            charge = coarse(a, n)
            if a >= 21 and n > 105:
                excess = a-(b-120)
                assert 0 <= excess <= 13
                charge = max(charge, right(n+excess)-excess)
            interior = max(interior, 11*n-30*charge)
    for n in range(120):
        rmax = max(rmax, 11*n-30*right(n))
    assert lmax <= 250 and rmax <= 180 and interior <= 430
    print("Maxima of relaxed endpoint losses", lmax, rmax, interior)
    assert max(lmax+rmax, interior) <= 430


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for case in ANCHORS:
        check(case)
    count()
    trim()
