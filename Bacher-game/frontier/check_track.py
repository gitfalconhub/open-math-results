"""Audit all aggregate claims in interval-traces.md. Run without -O."""
from fractions import Fraction
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions must be enabled")

rows = [list(map(int, s.split())) for s in Path(sys.argv[1]).read_text().splitlines()]
assert [r[0] for r in rows] == list(range(5, 961))
for row in rows:
    (k, actual, seed, born, lost, offers, stops, all_up, all_down,
     low, high, greedy, probes, further, depth, backward, forward, signs) = row
    assert min(row) >= 0
    assert actual + lost == seed + born
    assert born <= offers <= all_up and lost <= stops <= all_down
    assert low <= actual == greedy <= high
    assert further <= probes <= all_up + all_down
    assert depth <= 41 and (depth > 0) == (further > 0)
    assert signs == 2*(k-2) and backward == forward + 4
    assert backward == 2*(2*k)*((k+2)//3+1)+3 - ((2*((k+6)//7)+1)*(2*k)-1)
    if k >= 35:
        assert 4*(seed+offers) < k-2
assert [sum(c) for c in zip(*rows)][1:] == [
    41349, 41350, 5, 6, 22, 133, 23, 134, 41342, 41357, 41349,
    30, 16, 84, 225796380, 225792556, 918716]
assert sum(r[5] == r[6] == 0 for r in rows) == 948
assert [r[0] for r in rows if r[1] != r[2]] == [188, 252, 313]
assert [(r[0], r[14]) for r in rows if r[14] == 41] == [(252, 41)]
assert max((Fraction(r[2]+r[5], r[0]-2), r[0]) for r in rows if r[0] >= 35) == (Fraction(9, 40), 42)
print("956 rows, 459358 edges, 41349 changes, 30 queries, 16 expanded, maximum depth 41")
