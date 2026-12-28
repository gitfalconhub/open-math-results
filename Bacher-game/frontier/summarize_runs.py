"""Summarize the finite run and alternation tests from run_check.cpp."""
from pathlib import Path
import sys


def report(path):
    rows = {}
    for line in Path(path).read_text().splitlines():
        if not line.startswith("row "):
            continue
        fields = list(map(int, line.split()[1:]))
        assert len(fields) == 19
        (k, time, lo, hi, runs, final, actual, differences, onset, left, right,
         births, splits, half_diff, half_runs, e3, e5, o3, o5) = fields
        assert k == 8 + len(rows) and time == (k + 2) // 3 + 1
        assert 1 <= hi <= lo <= time and 1 <= onset <= lo
        assert final <= min(runs, actual)
        rows[k] = fields
    return rows


def summarize(rows):
    if not rows:
        raise ValueError("Use maximum k at least 8")
    print("Range", min(rows), max(rows))
    print("Distinct cut and final words", sum(r[7] > 0 for r in rows.values()))
    print("Strict run bounds", sum(r[4] > r[5] for r in rows.values()))
    print("Cut above half time", sum(2*r[2] > r[1] for r in rows.values()))
    print("Mismatches at half time", sum(r[13] for r in rows.values()))
    for percent in [30, 20]:
        bad = [k for k, r in rows.items() if 200*r[4] >= percent*(k-2)]
        print("Last row missing strict", percent, "percent bound", max(bad, default=None))
    for i, word in enumerate(["101", "10101", "010", "01010"], 15):
        scale = 10 if len(word) == 3 else 40
        bad = [k for k, r in rows.items() if scale*r[i] >= (k-1)//2]
        print("Last row at or above threshold for", word, max(bad, default=None))
    for k in [116, 619]:
        if k in rows:
            print("k, time, first and last cuts, cut and final runs, differences",
                  *rows[k][:6], rows[k][7])


if __name__ == "__main__":
    summarize(report(sys.argv[1]))
