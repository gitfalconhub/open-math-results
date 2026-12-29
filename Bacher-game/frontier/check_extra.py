"""Replay the extra retained-edge proof hints with ordinary Python 3.

Run beside Extra47.lean, Extra75.lean, Anchor103.lean, Extra115.lean and check_apart.py.
The local-rule reconstruction follows check_six.py. Concrete arithmetic
checks test coordinates, without assuming any game actually has the masks.
"""

from math import factorial, gcd
from pathlib import Path
import re

from check_apart import concrete, inputs

def read(name):
    source = Path(__file__).with_name(name + ".lean").read_text(encoding="utf8")
    body = source.split("rebuild_local w r", 1)[1]
    data = re.findall(r'"([0-9 \n]+)"', body)
    assert len(data) == 3
    return [[tuple(map(int, line.split())) for line in part.splitlines()]
            for part in data]


def pins_for(name):
    text = Path(__file__).with_name(name + ".lean").read_text(encoding="utf8")
    entries = re.findall(r"  m(\d+) : (¬?)w.E (\d+) (\d+) (\d+)\n", text)
    assert [int(v[0]) for v in entries] == list(range(len(entries)))
    pins = [(int(a), int(t), int(z), int(not flag)) for _, flag, a, t, z in entries]
    assert len(set(site[:3] for site in pins)) == len(pins)
    return pins


def claims(atoms, pins, r):
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(atoms) == len(ids)
    table = [(ids[0, a, t, z] ^ (1-bit),) for a, t, z, bit in pins]
    # The surface coordinate of physical site r is 46.
    if r == 103:
        # A failed retained triple at center 102 in one of the two readings.
        table.append(tuple(ids[0, 0, t, z] ^ int(z == 44)
                           for t in (3, 1) for z in (42, 44, 46)))
    elif r == 47:
        table.append((ids[2, 1, 0, 42],))
    else:
        # Deny a common one at r-1 and optionally r+7.
        for z in ((44, 60) if r == 75 else (44,)):
            table.append((ids[0, 0, 3, z] ^ 1, ids[0, 0, 1, z] ^ 1))
        # Deny the ordinary one at r+5 in the earlier word.
        table.append((ids[0, 0, 3, 56] ^ 1,))
    return table


def arithmetic(pins, start):
    cases = 0
    for endpoint in (165, 285, 405):
        for multiple in (1, 7):
            x = multiple * 2 * factorial(6*(endpoint+13)) - 1
            k = 60*x + 59
            q = k//3
            assert k % 360 == 359 and k > 3*endpoint + 100
            for r in range(start, endpoint+1, 120):
                anchor = r - 12
                assert 35 <= anchor and anchor + 32 <= endpoint
                for a, t, z, bit in pins:
                    assert (a, t) in ((0,0),(2,0),(4,0),(6,3),(8,4),(10,4))
                    assert 16 <= z <= 64 and z % 2 == 0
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


def check(start):
    name = 'Anchor103' if start == 103 else 'Extra' + str(start)
    atoms, rows, steps = read(name)
    assert all(0 <= a <= 2 and min(r, t, z) >= 0 for a, r, t, z in atoms)
    pins = pins_for(name)
    table = claims(atoms, pins, start)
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
          arithmetic(pins, start), "arithmetic checks.")


def count():
    # Index i represents the possible retained center at 46 + 4*i.
    # Keep the preceding bit and the first crossing flag. The only
    # credits outside a retained triple cost at least one edge each.
    states = {(1, 0): 0}
    for i in range(30):
        trial = {}
        for (prev, flag), value in states.items():
            for active in (0, 1):
                if not active and (not prev or i in (0, 14, 26, 27)):
                    continue
                cost = value + 2*active
                if i == 9 and not flag and not active:
                    cost += 1
                if i == 17 and not active:
                    cost += 1
                state = active, (active if i == 7 else flag)
                trial[state] = min(cost, trial.get(state, cost))
        states = trial
    assert min(states.values()) == 34
    print("Minimum charge on the 120 edges from site 45 to 165 is 34.")


def change_count(v, a, b):
    return sum(v(j) != v(j+1) for j in range(a, b))


def abstract():
    # Every second candidate center and one further center are retained.
    centers = {46+4*i for i in range(0, 30, 2)} | {154}
    fixed = {s % 120 for s in centers}

    def u(s):
        return s % 120 in fixed | {80, 81, 0, 1}

    def final(s):
        return s % 2 == 0

    def kept(s):
        return (u(s), u(s+1)) == (final(s), final(s+1))

    for s in range(45, 165):
        if s % 4 == 3:
            assert not u(s)
        if s % 4 == 2:
            assert s % 120 in fixed or (s+4) % 120 in fixed
        if s in centers:
            assert (u(s-1), u(s), u(s+1)) == (False, True, False)
    assert {46, 102, 150, 154} <= centers and kept(79) and kept(119)
    for left, right, charge in ((45, 101, 15), (101, 149, 13), (149, 165, 6)):
        assert sum(kept(s) for s in range(left, right)) == charge
        assert change_count(u, left, right) == charge+charge%2
    assert sum(kept(s) for s in range(45, 165)) == 34
    assert change_count(u, 45, 165) == 36
    print("Abstract words attain 34 retained edges and 36 earlier changes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for start in (47, 75, 103, 115):
        check(start)
    count()
    abstract()
