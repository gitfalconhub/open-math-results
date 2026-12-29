"""Read BeltCopy.lean, recover each clause and replay its propagation hints.

Run with Python 3 in this directory. An optional argument is the
file produced by check_suffix.cpp. No solver or Lean install needed.
"""

from pathlib import Path
from collections import Counter
from itertools import groupby
from math import isqrt
from fractions import Fraction
import re
import sys

from check_apart import inputs


def coord(op, a, t, z, q, r):
    """Check a used rule against concrete heap coordinates."""
    i = 6*q+2
    row = i-a
    x = (2*q+1-t)*i + 2*r + z-24
    b = x//row
    assert x > 2*row and x % 2 == z % 2
    assert x-row == (2*q-t)*i + 2*r + z+a-24
    if op in (2, 13):
        assert b % 2
    if op == 3:
        assert b % 2 == 0
    m = row if row % 2 else row-1
    h = 2*((m+8)//6)
    if op == 4:
        assert row == m and x % 2 == 0 and x > (h-1)*m
    if op == 5:
        assert row == m and b % 2 == 0 and 4 <= b < m-1
        assert (m-2)*(2*((m+6)//6))+1 <= m*b
    if op >= 7:
        assert x >= m*h + (row-m)
        if op == 7:
            assert row == m
        else:
            assert row != m and x % 2 == (op < 12)


def recover(atoms, lines, src):
    rules = dict(main=0, next=1, mixed=2, shut=3, wash=4, drift=5,
                 fixed=7, offE=9, offD=10, offH=11, invE=12, invH=13, invD=14)
    def pos(t, z):
        return 2*atoms.index((0, 0, t, z))
    right, left, old = pos(1, 24), pos(1, 22), pos(3, 24)
    db, cells = [], set()
    assert len(lines) == len(src)
    for j, (s, clause) in enumerate(zip(lines, src)):
        assert s.startswith("  have a" + str(j) + " :")
        assert clause[0] == j+20
        if ":= r." in s:
            key, *vals, end = s.split(":= r.")[1].split()
            assert end == "rfl"
            op = rules[key]
            vals = list(map(int, vals))
            if op == 4:
                vals.insert(1, 1)
            elif op == 5:
                vals = [3, 2] + vals
            elif op >= 7:
                vals.insert(0, 5 if op == 7 else 4)
            claim, locs = inputs(atoms, [(op, *vals, *clause[1:])])
            db.extend(claim)
            cells.update(locs)
        else:
            assert ("changed " in s) != ("lost " in s)
            assert ("iff_of_false" in s) != ("iff_of_true" in s)
            y = left if "changed " in s else old
            neg = int("iff_of_true" in s)
            assert clause[1:] == (right ^ neg, y ^ neg)
            db.append(clause[1:])
    return db, cells


def check(h, text):
    start, proof = text.split("rebuild_local w r")
    hyps = [s for s in start.splitlines() if s.startswith("  have a")]
    parts = re.findall(r'"([0-9 \n]+)"', proof)
    assert len(parts) == 3
    atoms, src, lines = [[tuple(map(int, s.split())) for s in block.splitlines()]
                         for block in parts]
    db, cells = recover(atoms, hyps, src)
    cases = 0
    for q in (12, 13, 14, 19, 22, 40, 75, 100, 250, 1000, 1000000):
        lo, hi = (q+3, 2*q+1) if h == 1 else (2*q+2, 3*q)
        sites = range(lo, hi+1) if q <= 250 else sorted({lo, (lo+hi)//2, hi})
        for r in sites:
            for cell in cells:
                coord(*cell, q, r)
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
    rows = errors = lost = intervals = sites = 0
    fifth, square, cube, diff = [], [], [], []
    worst, shortest, quiet = (Fraction(-1),), (10**6,), (Fraction(-1),)
    with open(path) as data:
        for line in data:
            *nums, old, final = line.split()
            k, changes, mistakes, gone, n = map(int, nums)
            assert k == 37 + 3*rows and len(old) == len(final) == k-1
            rows += 1
            q = k//3
            assert changes == sum(x != y for x, y in zip(old, old[1:]))
            z = old[q+1:]
            assert len(z) == 2*q-1 and n == len(z)*(len(z)-1)//2
            errors += mistakes
            lost += gone
            intervals += n
            sites += len(z)-1
            if old != final:
                diff.append(k)
            length = max(len(list(g)) for _, g in groupby(z))-1
            if length**2 < k:
                square.append(k)
            if length**3 < k:
                cube.append(k)
            if 5*changes > k-2:
                fifth.append(k)
            worst = max(worst, (Fraction(changes, k-2), k, changes))
            shortest = min(shortest, (Fraction(length**2, k), k, length))
            b = isqrt(k-1)+1
            cost = min(sum(x != y for x, y in zip(z[j:j+b], z[j+1:j+b+1]))
                       for j in range(len(z)-b))
            quiet = max(quiet, (Fraction(cost, b), k, b, cost))
    assert rows
    print(rows, "rows,", sites, "edges,", intervals, "nonempty intervals")
    print(errors, "suffix discrepancies,", lost, "erasures")
    print("Whole words differ at", len(diff), "rows")
    print("Whole rate over 1/5", len(fifth), "rows, last five", fifth[-5:])
    print("Worst whole rate, k, changes", worst)
    print("Shortest run by squared edges / k, k, edges", shortest)
    print("No square-root run", len(square), "rows, last five", square[-5:])
    print("No cube-root run", len(cube), "rows, last five", cube[-5:])
    print("Worst minimum square-root window rate, k, edges, changes", quiet)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    source = Path(__file__).with_name("BeltCopy.lean").read_text()
    for h, block in enumerate(source.split("theorem ")[1:], 1):
        assert h <= 2
        check(h, block)
    assert h == 2
    if len(sys.argv) > 1:
        examples(sys.argv[1])
