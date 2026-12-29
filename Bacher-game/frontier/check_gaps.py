"""Read check_gaps.cpp output and independently test the matching rule."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check_match(stock, want):
    # Try every admissible way to fund demands, including paying externally.
    @lru_cache(None)
    def optimum(j, occupied):
        if j == len(want):
            return 0
        if not want[j]:
            return optimum(j+1, False)
        options = [1+optimum(j+1, False)]
        if stock[j] and not occupied:
            options.append(optimum(j+1, False))
        if stock[j+1]:
            options.append(optimum(j+1, True))
        return min(options)

    free = stock[0]
    extra = unused = 0
    for j, demand in enumerate(want):
        missing = demand and not free and not stock[j+1]
        extra += missing
        unused += free and not demand
        free = stock[j+1] and (not demand or free)
    assert extra == optimum(0, False)
    assert sum(want)+unused+free == sum(stock)+extra
    # Count pairs of successive empty slots joined entirely by demands.
    holes = [i for i, value in enumerate(stock) if not value]
    assert extra == sum(all(want[a:b]) for a,b in zip(holes,holes[1:]))


def main(path):
    cases = 0
    for n in range(8):
        for line in product((False, True), repeat=2*n+1):
            check_match(line[:n+1], line[n+1:])
            cases += 1
    rows = [list(map(int, s.split())) for s in Path(path).read_text().splitlines()]
    assert [r[0] for r in rows] == list(range(5,5+len(rows))) and rows
    for row in rows:
        (k, changes, full, start, price, distance, steps, gains,
         tests, depth6, forced, longer, longest, paid, saved,
         first_ok, cost_at_first, net_gains, separate) = row
        i, T = 2*k, (k+2)//3+1
        assert changes <= full <= changes+2 and full%2
        assert full <= start+price
        assert 0 <= distance <= k-1
        assert steps == 2*i*(T-1) and 0 <= gains <= tests <= steps
        assert depth6 == (steps if k<=180 else 2*i*(T-(k+6)//7+1))
        assert 0 <= forced + longer <= paid and saved >= 0 and 0 <= longest <= 6
        assert 0 <= net_gains <= separate <= 6*depth6
        assert 0 <= cost_at_first <= tests
        if first_ok >= 0:
            assert 2*i+1 <= first_ok < 2*i*T+1
        if 43 <= k <= 960:
            assert 4*(start+price) < k-2
    print("Matching cases", cases)
    print("Rows and final k", len(rows), rows[-1][0])
    print("Single-row cuts", sum(r[6] for r in rows))
    print("Six-row cuts", sum(r[9] for r in rows))
    print("Single, longer, maximum length",
          sum(r[10] for r in rows),sum(r[11] for r in rows),max(r[12] for r in rows))
    print("Upward increments before and after grouping",
          sum(r[18] for r in rows),sum(r[17] for r in rows))
    target = [r for r in rows if 43<=r[0]<=960]
    if target:
        print("Different readings", sum(r[5]>0 for r in target))
        r = max(target,key=lambda a:(a[3]+a[4])/(a[0]-2))
        print("Largest ratio", r[3]+r[4], "/", r[0]-2, "at", r[0])
    if rows[-1][0]>=253:
        print("Example k V Vfull start price changed", *rows[253-5][:6])


if __name__ == "__main__":
    main(sys.argv[1])
