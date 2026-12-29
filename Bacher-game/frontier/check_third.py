"""Reconstruct the new local obligations and count changes in each segment.

Run with ordinary Python 3 beside both Pay and More modules, check_apart.py
and check_extra.py. The proof replay follows check_extra.py.
"""

from itertools import product
from math import factorial, gcd

from check_apart import concrete, inputs
from check_extra import read, pins_for


# Surface coordinate of the endpoint in each test.
origin = {43: 38, 55: 46, 79: 46, 87: 56, 107: 58, 111: 52}


def arithmetic(pins, start):
    cases = 0
    for endpoint in (165, 285, 405):
        for multiple in (1, 7):
            x = multiple * 2 * factorial(6*(endpoint+13)) - 1
            k = 60*x + 59
            q = k//3
            assert k % 360 == 359 and k > 3*endpoint + 100
            shift = (origin[start] - 22)//2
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


def check(start):
    name = ('Pay' if start < 70 else 'More') + str(start)
    atoms, rows, steps = read(name)
    assert all(0 <= a <= 2 and min(r, t, z) >= 0 for a, r, t, z in atoms)
    pins = pins_for(name)
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(atoms) == len(ids)
    table = [(ids[0, a, t, z] ^ (1-bit),) for a, t, z, bit in pins]
    max_label = {55: 5, 79: 4}.get(start, 6)
    assert {1+a//2 for a, _, _, _ in pins} == set(range(1, max_label + 1))
    print(name, "input counts by label", [sum(1+a//2 == d for a, _, _, _ in pins)
                                           for d in range(1, max_label + 1)])
    if start == 43:
        # Deny the simultaneous ones at 38 and 42 and each single alternative.
        table.append((ids[0, 0, 3, 28] ^ 1, ids[0, 0, 3, 36] ^ 1))
        table.extend((ids[0, 0, 3, z] ^ 1,) for z in (40, 48, 52))
    else:
        # A single site s represents u(s). The optional extra triple
        # beginning at b represents u(b..b+2) = 101.
        sites = {55: (54,), 79: (76, 78), 87: (74, 86),
                 107: (90, 96, 97, 98, 104),
                 111: (90, 96, 97, 98, 108, 110)}
        def bit(s):
            return ids[0, 0, 3, origin[start] + 2*(s-start)]
        table.extend((bit(s) ^ 1,) for s in sites[start])
        if start in (87, 111):
            b = start-7
            table.append((bit(b) ^ 1, bit(b+1), bit(b+2) ^ 1))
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


def slot_count(start, n, required):
    # Every fourth site is zero. Enumerate indicators of nonempty slots.
    # Positive centers force a nonempty slot. If a retained edge occurs
    # between two sites of a slot, one of those sites must be positive.
    best = 4*n
    for active in product((False, True), repeat=n):
        if any(not (left or right) for left, right in zip(active, active[1:])):
            continue
        if not any(active[i] for i in required):
            continue
        if not active[0]:
            continue
        best = min(best, 2*sum(active))
    assert best == 14
    print("Minimum on", start, "to", start+4*n, "is", best)


def front():
    # Sites 27,31,35,39,43,47,51 are zero. Record the remaining 18 bits.
    best = 24
    for flags in product((False, True), repeat=18):
        u = {s: False for s in range(27, 52)}
        u.update(zip((s for s in u if s%4 != 3), flags))
        if not all(u[s] and not u[s-1] for s in (30, 34, 46)):
            continue
        if not (u[38] or u[42]):
            continue
        if not ((u[38] and u[42]) or u[44] or u[48] or u[50]):
            continue
        best = min(best, sum(u[s] != u[s+1] for s in range(27, 51)))
    assert best == 10
    print("Minimum on 27 to 51 is", best)


def tail():
    # Keys here are RIGHT endpoints. Minimize over abstract slot occupancies.
    # If a triple 101 is forced, charge two extra changes in its slot.
    def patterns(left, choices):
        for flags in product((False, True), repeat=12):
            if not flags[0] or any(not (x or y) for x, y in zip(flags, flags[1:])):
                continue
            state = dict(zip(range(left+4, left+49, 4), flags))
            if any(state[r] for r in choices):
                yield state

    best = 96
    west = list(patterns(51, (75, 83)))
    east = list(patterns(99, (115, 123)))
    for w in west:
        if not w[79]:
            continue
        a = 2*sum(w.values())
        if not w[75] and not w[87]:
            if not w[83]:
                continue
            a += 2
        if a < 16:
            assert not w[91] and not w[99]
        for e in east:
            b = 2*sum(e.values())
            if not w[91] and not w[99]:
                if not e[107]:
                    continue
                if not e[111]:
                    b += 2
            best = min(best, a+b)
    assert best == 30
    print("Joint minimum on 51 to 147 is", best)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for start in origin:
        check(start)
    front()
    slot_count(51, 12, (5, 7))
    slot_count(99, 12, (3, 5))
    tail()
    print("Total lower bound 40 changes on 120 edges.")
