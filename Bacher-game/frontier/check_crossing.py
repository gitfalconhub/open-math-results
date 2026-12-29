"""Read CrossingCore.lean, recover each clause and replay its propagation hints.

Run with Python 3 in this directory. An optional argument is the
file produced by check_crossing.cpp. No solver or Lean install needed.
"""

from pathlib import Path
from collections import Counter
from fractions import Fraction
import re
import sys

from check_apart import inputs


def coord(op, a, t, z, k, j, r):
    """Check the local rule's parity, lag, gate, and regularity domain."""
    i = 2*k
    row = i-a
    x = (2*j+1-t)*i + 2*r + z-24
    b = x//row
    assert 0 <= a <= 4 and 1 <= t <= 3 and 18 <= z <= 28
    assert b == 2*j+1-t+(a >= 2)
    assert x > 2*row and x % 2 == z % 2
    assert x-row == (2*j-t)*i + 2*r + z+a-24
    if op in (2, 13):
        assert b % 2
    if op == 3:
        assert b % 2 == 0
    if op >= 9:
        assert a == 4 and x % 2 == (op < 12)
        assert t != 3 or z >= 20
        assert x >= i*2*(j-1)+2*r-4
        if k % 3 <= 1 and j == k//3:
            assert x >= (i-5)*2*j+1


def recover(h, atoms, lines, src):
    rules = dict(main=0, next=1, mixed=2, shut=3,
                 offE=9, offD=10, offH=11, invE=12, invH=13, invD=14)
    def pos(a, t, z):
        return 2*atoms.index((0, a, t, z))
    if h == 1:
        p, q = pos(0, 1, 24), pos(0, 3, 24)
        extra = {(p, q), (p ^ 1, q ^ 1)}
    else:
        extra = {(pos(1, 1, 22),), (pos(1, 3, 24) ^ 1,)}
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
            if op >= 9:
                vals.insert(0, 4)
            claim, locs = inputs(atoms, [(op, *vals, *clause[1:])])
            db.extend(claim)
            cells.update(locs)
        else:
            c = clause[1:]
            extra.remove(c)
            if h == 1:
                assert ("iff_of_true" in s) == bool(c[0] % 2)
                assert ("iff_of_false" in s) == (c[0] % 2 == 0)
            else:
                assert ("n hit" in s) == (c[0] % 2 == 0)
                assert (":= lost" in s) == bool(c[0] % 2)
            db.append(c)
    assert not extra
    return db, cells


def check(h, text):
    start, proof = text.split("rebuild_local w r")
    hyps = [s for s in start.splitlines() if s.startswith("  have a")]
    parts = re.findall(r'"([0-9 \n]+)"', proof)
    assert len(parts) == 3
    atoms, src, lines = [[tuple(map(int, s.split())) for s in block.splitlines()]
                         for block in parts]
    db, cells = recover(h, atoms, hyps, src)
    cases = 0
    for j in (12, 13, 14, 19, 22, 40, 75, 100, 250, 1000, 1000000):
        for k in (3*j, 3*j+1, 3*j+2, 4*j, 13*j, j*j):
            lo, hi = k+4-2*j, k-j-7
            sites = range(lo, hi+1) if j<=250 else sorted({lo,(lo+hi)//2,hi})
            for r in sites:
                for cell in cells:
                    coord(*cell, k, j, r)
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
    totals = [0]*6
    anchors, windows, every, none = [], [], [], []
    for idx, line in enumerate(Path(path).read_text().splitlines(), 36):
        k,last,all_,local,paid,diff,uncert,missed,j,v,square,n,low = map(int, line.split())
        assert idx == k
        assert all_ == (k//3-10)*(k//3-9)//2-1
        assert 0 <= paid <= local <= all_ and 0 <= diff <= all_-local
        assert 0 <= missed <= uncert <= all_ and 0 <= low <= n
        for a, val in enumerate((all_, local, paid, diff, all_-uncert, missed)):
            totals[a] += val
        if j:
            anchor = max(k+4-2*j, (last+4-4*k*(j-1))//2+1)
            width = k-j-9-anchor
            assert 0 <= v <= width
            anchors.append((k, j, v, width))
        if n:
            windows.append((k,square,n,low))
            if low: every.append(k)
            else: none.append(k)
    print("Last k", k, "rows", k-35)
    print("Sites, ready sites, backward hits, step mismatches, chosen sites, "
          "early/final mismatches", totals)
    print("Rows with a nonempty certified interval", len(anchors), "last", anchors[-1:])
    print("Square-root width", len(windows), "rows, last", windows[-1:])
    print("Rows with at least one fifth-rate certificate", len(every),
          "exceptions", len(none), none[-10:])
    if windows:
        print("Square-root intervals, with at most one change per five edges",
              sum(r[2] for r in windows), sum(r[3] for r in windows))
        print("Max and min first time / k",
              max((Fraction(s,k),k) for k,s,n,low in windows),
              min((Fraction(s,k),k) for k,s,n,low in windows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    source = Path(__file__).with_name("CrossingCore.lean").read_text()
    for h, block in enumerate(source.split("theorem ")[1:], 1):
        assert h <= 2
        check(h, block)
    assert h == 2
    if len(sys.argv) > 1:
        examples(sys.argv[1])
