"""Validate the direct run for k <= 960 and regenerate the Lean inputs."""
from fractions import Fraction
from pathlib import Path
import sys
from subprocess import check_output

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

rows = [tuple(map(int, line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
assert [r[0] for r in rows] == list(range(5, 1921))
assert all(len(r) == 17 for r in rows)
totals = [sum(c) for c in zip(*rows)]
assert totals == [
    1844150, 41349, 83355, 34, 17830, 6518395, 501942, 10532, 5835,
    117186, 0, 140795, 341, 24, 5470, 491410, 55581,
]
for r in rows:
    k = (r[0] + 1) // 2
    assert r[4] == ((k+2)//3 if r[0] <= 440 else 1)
    assert r[5] == r[4] * (r[0]-1)
    assert r[6] == r[7] + r[15]
    assert r[8] == sum(r[12:15])
    assert r[11] == (r[5]*r[0]//2 if r[0] <= 50 else 0)
ordinary = {r//2: (v, e, u) for r, v, e, u, *_ in rows if r%2 == 0 and r >= 10}
assert all(v <= e+u for v, e, u in ordinary.values())
assert {k: u for k, (_, _, u) in ordinary.items() if u} == {
    188: 2, 189: 2, 238: 7, 244: 4, 245: 2, 250: 2, 252: 9, 313: 6,
}
ratios = {k: Fraction(e+u, k-2) for k, (_, e, u) in ordinary.items()}
for start, limit, expected, where in [
    (43, Fraction(3, 10), Fraction(16, 60), 62),
    (63, Fraction(1, 4), Fraction(24, 105), 107),
]:
    assert ratios[start-1] >= limit
    assert max(v for k, v in ratios.items() if k >= start) == expected < limit
    assert ratios[where] == expected
    print("k >=", start, "maximum ratio", expected, "at", where)
print("Totals", totals)

base = Path(__file__).resolve().parent
defs = check_output([sys.executable, str(base/"grid_generator.py")], text=True).strip()
assert defs in (base/"GridData.lean").read_text()
print("Lean bit tables reproduced.")
