"""Rebuild the local persistence certificate and optionally report game data.

Run with ordinary Python 3 next to PulseCore.lean and check_apart.py.
"""

from pathlib import Path
import sys
import re
from collections import Counter
from math import isqrt

from check_apart import inputs, concrete


def read():
    path = Path(__file__).with_name("PulseCore.lean")
    text = path.read_text().split("rebuild_local w r", 1)[1]
    parts = re.findall(r'"([0-9 \n]+)"', text)
    assert len(parts) == 3
    return [[tuple(map(int, row.split())) for row in group.splitlines()]
            for group in parts]


def pulse_inputs(atoms, src):
    # Entries below 20 use the paired rules checked by check_apart.py.
    # Entries at least 20 are local hypotheses, with the last denying
    # the 010 triple two units further down in quotient.
    db, cells = [], set()
    def pos(slot, kind, row, delay):
        return 2 * atoms.index((kind, row, delay, slot))
    def w(z):
        return pos(z, 0, 0, 1)
    def h(z):
        return pos(z, 1, 2, 0)
    def u(z):
        return pos(z, 0, 0, 3)
    pins = [
        (w(28),), (h(26)^1,), (w(30)^1,), (w(32),),
        (h(30),), (pos(30,2,1,0)^1,), (w(34)^1,),
        (u(30),u(32)^1,u(34))
    ]
    for row in src:
        if row[0] < 20:
            local, locs = inputs(atoms, [row])
            db.extend(local)
            cells.update(locs)
        else:
            assert 20 <= row[0] < 20+len(pins)
            claim = pins[row[0]-20]
            assert row[1:] == claim
            db.append(claim)
    return db, cells


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    atoms, src, lines = read()
    db, cells = pulse_inputs(atoms, src)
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



def examples(path):
    # Four mask bits, from least to most significant, record centers
    # 22, 26, 30 and 34 respectively.
    rows = 0
    old, both, hit, two = [], [], [], []
    triggers = 0
    with open(path, encoding="ascii") as source:
        for line in source:
            k, changes, stable, count, only, common, first = map(int, line.split())
            assert k == 12+rows and 0 <= stable <= changes <= k-2
            assert 0 <= common <= only < 16 and common & ~only == 0
            rows += 1
            triggers += count
            if k <= 35:
                continue
            if only & (only-1):
                two.append(k)
            if (only & 2 and only & 12) or (only & 4 and only & 3):
                old.append(k)
            if (common & 2 and common & 12) or (common & 4 and common & 3):
                both.append(k)
            if k % 12 == 11 and all(k % p for p in range(2, 1+isqrt(k))):
                if common & 6 & ~first:
                    hit.append(k)
    assert rows >= 25
    print("Rows 36 through", rows+11)
    print("At least two isolated ones among the four at q-1", two)
    print("The three tested pairs at q-1", old)
    print("The three pairs at all three readings", both)
    print("Primes 11 mod 12 with an isolated one at 26 or 30 at all three")
    print("and the associated 10 absent at the first reading", hit)
    print("Occurrences of the local rule checked on all rows 12 and up", triggers)


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        examples(sys.argv[1])
