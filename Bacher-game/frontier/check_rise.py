"""Summarize the direct legal-move and projected-route checks."""
from fractions import Fraction
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

rows = [tuple(map(int, line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
assert [r[0] for r in rows] == list(range(5, 1921))
for row in rows:
    (r, v, full, mass, starts, ends, offers, loose, steps, adds,
     lost, north, mix, multi, double, covered, directions, bound, seeded) = row
    assert multi == 0
    assert mass + starts == full + ends
    assert starts <= offers <= loose
    assert north + mix == adds <= steps
    assert starts <= adds and ends <= lost and double <= mix
    k = (r+1)//2
    x = (2*((k+6)//7)+1)*r-1
    assert steps == 2*r*((k+2)//3+1)+3-(r+5 if r <= 300 else x)
    if r%2 == 0 and k >= 5:
        assert v <= full <= v+2 and v <= seeded <= bound <= covered <= k-2
        assert covered <= directions <= 2*covered

s = {r[0]//2: r for r in rows if r[0]%2 == 0 and r[0] >= 10}
assert [k for k, r in s.items() if r[4]] == [238, 252, 313]
assert [k for k, r in s.items() if r[6]] == [188, 189, 238, 244, 245, 250, 252, 257, 313]
assert sum(r[4] for r in s.values()) == 5
assert sum(r[5] for r in s.values()) == 6
assert sum(r[6] for r in s.values()) == 23
assert sum(r[7] for r in s.values()) == 148
assert s[252][1:8] == (23, 23, 25, 1, 3, 6, 87)
assert max((Fraction(r[3]+r[6], k-2), k) for k, r in s.items() if k >= 35) == (Fraction(9, 40), 42)
assert s[34][3]+s[34][6] >= Fraction(32, 4)

assert max(k for k, r in s.items() if 10*r[17] >= 3*(k-2)) == 277
assert max((Fraction(r[17], k-2), k) for k, r in s.items() if k >= 278) == (Fraction(80, 277), 279)
assert [(k, r[1], r[18]) for k, r in s.items() if r[1] != r[18]] == [(188, 17, 18)]
assert [sum(c) for c in zip(*rows)] == [
    1844150, 41349, 41844, 41915, 9, 80, 5046289, 55263018, 452748950, 42132,
    48302, 21766, 20366, 0, 1352, 171060, 198315, 78209, 41350,
]
print("Checked", len(rows), "paired rows and", len(s), "ordinary words.")
print("Actual, previous-only, initialized totals:", *(sum(r[i] for r in s.values()) for i in (1, 17, 18)))
