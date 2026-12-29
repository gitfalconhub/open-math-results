"""Check the two packed proofs in the six-row argument with ordinary Python 3.

Run next to Left30Packed.lean, Left35Packed.lean and check_apart.py.
The arithmetic examples test the input coordinates and protection factors.
They do not assume that the actual game satisfies the prescribed masks.
"""

from math import factorial, gcd
from pathlib import Path
import re

from check_apart import concrete, inputs

# Each row gives the physical row offset, time delay, first surface
# coordinate, spacing, and ordinary values in increasing coordinate order.
EAST = [(0, 0, 24, 2, "101010101"),
        (2, 0, 20, 4, "01010"),
        (4, 0, 22, 6, "010"),
        (6, 3, 26, 8, "101"),
        (8, 4, 30, 10, "01"),
        (10, 4, 32, 12, "1")]
WEST = [(0, 0, 32, 2, "10101"),
        (2, 0, 28, 4, "010"),
        (4, 0, 24, 6, "10"),
        (6, 3, 34, 8, "10"),
        (8, 4, 38, 10, "0")]


def read(name):
    source = Path(__file__).with_name(name + ".lean").read_text(encoding="utf8")
    body = source.split("rebuild_local w r", 1)[1]
    data = re.findall(r'"([0-9 \n]+)"', body)
    assert len(data) == 3
    return [[tuple(map(int, line.split())) for line in part.splitlines()]
            for part in data]


def claims(atoms, pins, east):
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(atoms) == len(ids)

    def e(a, t, z):
        return ids[0, a, t, z]

    table = [(e(a, t, z) ^ (1-bit),) for a, t, z, bit in pins]
    # Failure of 010 on one of the two readings at q-1 or q.
    miss = tuple(e(0, t, z) ^ int(z == 38) for t in (3, 1) for z in (36, 38, 40))
    if east:
        # Or both candidate ordinary sources are absent.
        table += [miss + (e(0, 4, 40) ^ 1,), miss + (e(1, 5, 42) ^ 1,)]
    else:
        table += [miss]
    return table


def arithmetic(pins, east):
    cases = 0
    for endpoint in (35, 155, 275):
        for multiple in (1, 7):
            x = multiple * 2 * factorial(6*(endpoint+13)) - 1
            k = 60*x + 59
            q = k//3
            assert k % 360 == 359 and k > 3*endpoint + 100
            for r in range(35, endpoint+1, 120):
                anchor = r-9 if east else r-13
                for a, t, z, bit in pins:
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


def check(name, spec, east):
    atoms, rows, steps = read(name)
    assert all(0 <= a <= 2 and min(r, t, z) >= 0 for a, r, t, z in atoms)
    pins = [(a, t, z+i*stride, int(b))
            for a, t, z, stride, seq in spec for i, b in enumerate(seq)]
    table = claims(atoms, pins, east)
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
          arithmetic(pins, east), "arithmetic checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check("Left35Packed", EAST, True)
    check("Left30Packed", WEST, False)
