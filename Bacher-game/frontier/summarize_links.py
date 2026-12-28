"""Recompute the reported comparisons from linked_check.cpp, budget 11.

Run with Python 3, with assertions enabled. Give either a path or standard input.
"""
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def changes(word):
    return sum(a != b for a, b in zip(word, word[1:]))


def falls(word):
    return {r for r in range(1, len(word)) if word[r-1:r+1] == "10"}


def read_rows(lines):
    records = {}
    for line in lines:
        f = line.split()
        assert len(f) == 61
        (k, T, top, time_sum, actual, adjusted, j, ja, cost, rises,
         large_falls, missed, eligible, moved, segments, broken, steep) = map(int, f[:17])
        final, snapshot, raw, prior = f[17:20] + [f[30]]
        assert k == len(records) + 5 and T == (k+2)//3 + 1
        for word in (final, snapshot, raw, prior):
            assert len(word) == k-1 and set(word) <= set("01")
        assert changes(final) == actual and changes(snapshot) == adjusted
        assert actual + int(final[0]) <= cost == adjusted + int(snapshot[0])
        assert actual + int(final[0]) + int(final[-1]) <= 2*segments
        assert len(falls(final)) == j and len(falls(snapshot)) == ja
        assert falls(final) <= falls(snapshot)
        assert all(b == "0" or p == "1" for b, p in zip(final, snapshot))
        assert all(final[r-1] != "1" or snapshot[r] == final[r] for r in range(1,k-1))
        assert missed == len(falls(final) - falls(raw))
        assert moved == sum(a != b for a, b in zip(snapshot, raw))
        (longest, total_depth, extended, time_cut, front, available, isolated,
         different, probes, other) = map(int, f[20:30])
        assert isolated == sum(final[r:r+3] == "101" for r in range(k-3))
        assert probes == (T+1)*(k-1) - time_cut
        assert different == sum(a != b for a, b in zip(prior, final))
        assert 1 <= top <= front <= T
        tests = {}
        last_new = last_old = k-2
        for h in range(31, len(f), 5):
            width, new, old, unknown, free = map(int, f[h:h+5])
            assert actual <= new <= old <= last_old and new <= last_new
            assert 0 <= unknown <= k-1 and 0 <= free <= k-1
            tests[width] = (new, old, unknown, free)
            last_new, last_old = new, old
        assert list(tests) == [0, 1, 2, 3, 5, 11]
        records[k] = dict(drops=j, early=ja, missed=missed, cost=cost, moved=moved,
                          longest=longest, extended=extended, isolated=isolated, probes=probes,
                          tests=tests, final=final, raw=raw, prior=prior, snapshot=snapshot)
    return records


def main(lines):
    rows = read_rows(lines)
    assert rows
    def first(predicate):
        return next((k for k, row in rows.items() if predicate(row)), None)

    def tail(stat, num=3, den=10):
        return max((k for k, row in rows.items() if den*stat(row) >= num*(k-2)), default=4) + 1

    print(len(rows), "rows through", max(rows), "with", sum(k-1 for k in rows), "sites")
    for key in ("drops", "early", "missed", "moved", "extended", "isolated", "probes"):
        print(key, sum(row[key] for row in rows.values()))
    print("first missed drop", first(lambda row: row["missed"]))
    print("first unadjusted cost below actual changes", first(
        lambda row: changes(row["raw"]) + int(row["raw"][0]) < changes(row["final"])))
    print("longest interval and row", max((row["longest"], k) for k, row in rows.items()))
    print("adjusted cost below 30% and 20% from",
          tail(lambda row: row["cost"]), tail(lambda row: row["cost"], 1, 5))
    print("width, strict improvements, max saving, first row attaining max, "
          "below 30% from (new, old)")
    for width in rows[5]["tests"]:
        savings = {k: row["tests"][width][1] - row["tests"][width][0]
                   for k, row in rows.items()}
        high = max(savings.values())
        print(width, sum(d > 0 for d in savings.values()), high,
              next(k for k, d in savings.items() if d == high),
              tail(lambda row: row["tests"][width][0]),
              tail(lambda row: row["tests"][width][1]))
    for k in (13, 35, 51):
        if k in rows:
            print(k, *(rows[k][s] for s in ("final", "snapshot", "raw", "prior")))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main(sys.stdin)
    else:
        with open(sys.argv[1], encoding="ascii") as stream:
            main(stream)
