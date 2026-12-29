"""Check the two-fill proof hints in plain Python 3, without a SAT solver.

From the paired row rules, instantiate the finite clauses at several
concrete quotient pairs. Reconstruct each input by its tag and check
the complete chain of unit propagations. The Lean proof separately
derives the rules for every eligible row and interval.
"""

from pathlib import Path
from collections import Counter
from math import isqrt
import sys
import re


def read():
    path = Path(__file__).with_name("FlowApart.lean")
    text = path.read_text().split("rebuild_local w r", 1)[1]
    parts = re.findall(r'"([0-9 \n]+)"', text)
    assert len(parts) == 3
    return [[tuple(map(int, row.split())) for row in group.splitlines()]
            for group in parts]


def site(a, t, z):
    return (0 <= a <= 24 and 0 <= t <= 18 and 1 <= z
            and 24 + a*(t+1) < 36 + z + (a % 3)*72 + (a//3)*(a+2)
            and z + (a//3)*(a+4) + a < 60 + a*(t+1) + (2-a % 3)*72)


def concrete(cells, b, eta, s):
    """Alternative check of each used law by actual heap coordinates."""
    i = 3*b - eta
    assert b >= 72 and b % 2 == 0 and 18 <= s <= i//2-b-18
    for tag, a, t, z in cells:
        assert site(a, t, z)
        row = i-a
        x = (b-1-t)*i + 2*s + z - 24
        q = x//row
        assert 2*row < x and q == b-1-t+a//3
        assert x % 2 == z % 2
        assert x-row == (b-2-t)*i + 2*s + z + a - 24
        if tag in (2, 13):
            assert q % 2 == 1
        if tag == 3:
            assert q % 2 == 0
        m = row if row % 2 == 1 else row-1
        h = 2*((m+8)//6)
        if tag == 4:
            assert row == m and x % 2 == 0 and x > (h-1)*m
        if tag == 5:
            assert (row == m and q % 2 == 0 and 4 <= q < m-1
                    and (m-2)*(2*((m+6)//6))+1 <= m*q)
        if tag >= 6:
            assert x >= m*h+(row-m) and site(i-m, t, z)
            if tag <= 8:
                assert row == m
            else:
                assert row != m and x % 2 == (tag < 12)


def inputs(atoms, src):
    ids = {key: 2*j for j, key in enumerate(atoms)}
    assert len(ids) == len(atoms)
    E = lambda a, t, z: (0, a, t, z)
    H = lambda a, t, z: (1, a, t, z)
    D = lambda a, t, z: (2, a, t, z)
    db = []
    cells = set()
    for row in src:
        op = row[0]
        assert 0 <= op <= 14 or 20 <= op <= 26
        tail = 1 if op >= 20 else [4,4,4,3,3,3,3,3,3,3,3,3,4,4,4][op]+1
        args = row[1:tail]
        def no(x):
            return ids[x] ^ 1
        if op < 15:
            a, t, z, *which = args
            cells.add((op, a, t, z))
            eu, hu, du = E(a,t,z), H(a,t,z), D(a,t,z)
            lag = E(a,t+1,z+a)
            if op in (0, 1, 2, 12, 13, 14):
                out, blockers = {
                    0: (eu, (E(a+1,t,z), E(a,t,z-1), H(a,t,z-1), lag)),
                    1: (du, (D(a+1,t,z), D(a,t,z-1), hu)),
                    2: (hu, (D(a+1,t,z), H(a+1,t,z), H(a,t,z-1), eu)),
                    12: (eu, (lag,)), 13: (hu, (eu,)), 14: (du, (hu,)),
                }[op]
                choice, = which
                assert 0 <= choice <= len(blockers)
                if choice:
                    target = (no(blockers[choice-1]), no(out))
                else:
                    target = (ids[out], *(ids[y] for y in blockers))
            elif op in (5, 6, 7):
                target = (ids[eu if op == 6 else du] ^ int(z % 2 == 0),)
            else:
                target = (no({3: hu, 4: eu, 8: hu, 9: eu, 10: du, 11: hu}[op]),)
        else:
            target = (
                (ids[H(2,0,22)],), (no(E(0,1,26)),),
                (ids[D(1,0,26)],ids[E(0,1,28)]),
                (no(D(1,0,28)),), (no(D(1,0,32)),),
                (ids[D(1,0,30)],), (ids[D(1,0,38)],)
            )[op-20]
        assert target == row[tail:], row
        db.append(target)
    return db, cells


def examples(path):
    """Optional separate check on the output of fast_check.cpp."""
    count, primes = 0, 0
    possible = {"000101010", "010100010", "010101010"}
    threshold, matched = [], []
    with open(path, encoding="ascii") as source:
        for line in source:
            fields = line.split()
            k, q = map(int, fields[:2])
            assert k == count+12 and k//3 == q
            final, old = fields[-2:]
            assert len(final) == len(old) == k-1
            assert old[k-2*q-1:] == final[k-2*q-1:]
            count += 1
            if k < 30:
                continue
            word = old[20:29]
            if word in possible:
                matched.append((k, word))
            if k % 12 == 11 and all(k % p for p in range(2, 1+isqrt(k))):
                primes += 1
                if sum(x != y for x,y in zip(word,word[1:])) >= 6:
                    threshold.append((k, word))
    assert count > 18
    print("Rows 30 through", count+11, "matching one of the three words", matched)
    print("Primes congruent to 11 modulo 12", primes)
    print("Of those, six or more changes", threshold)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    atoms, src, lines = read()
    db, cells = inputs(atoms, src)
    cases = 0
    for b in (72, 74, 76, 100, 132, 252, 520, 1000):
        for eta in (2, 4):
            end = (3*b-eta)//2-b-18
            for s in sorted({18, (end+18)//2, end}):
                if 18 <= s <= end:
                    concrete(cells, b, eta, s)
                    cases += 1
    stats = Counter()
    for row in lines:
        k = row[0]
        claim, reasons = row[1:k+1], row[k+1:]
        assert reasons and all(0 <= x < 2*len(atoms) for x in claim)
        assert all(0 <= j < len(db) for j in reasons)
        false = set(claim)
        assert all(x ^ 1 not in false for x in claim)
        for j in reasons:
            missing = set(db[j])-false
            stats["reasons"] += 1
            if not missing:
                stats["conflicts"] += 1
                break
            assert len(missing) == 1
            false.add(missing.pop() ^ 1)
        else:
            raise ValueError("A proof step did not close")
        db.append(claim)
    assert db[-1] == () and stats["conflicts"] == len(lines)
    print(len(atoms), "atoms,", len(src), "inputs,", len(lines), "derived clauses")
    print(stats["reasons"], "reasons,", len(cells), "local instances,", cases, "coordinate checks")
    print("Final clause empty")


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        examples(sys.argv[1])
