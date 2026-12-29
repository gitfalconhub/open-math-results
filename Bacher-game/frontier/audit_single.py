"""Compare a literal legal-move table, an independent parity recurrence,
and the signed scan. See single-labels.md for the three input commands.
"""
import sys
from pathlib import Path


def variation(word, a, n):
    assert 1 <= a and a+n <= len(word)
    return sum(x != y for x, y in zip(word[a-1:a+n-1], word[a:a+n]))


def rows(path):
    first, last = {}, {}
    for line in Path(path).read_text().splitlines():
        k, t, left, right, word = line.split()
        k, t = int(k), int(t)
        assert len(word) == k-1 and set(word) <= set('01')
        if k > 91:
            assert [variation(word, a, 20) for a in (51, 71)] == [int(left), int(right)]
        table = last if t == (k+2)//3+1 else first
        assert table is last or t == k//3-1
        assert k not in table
        table[k] = word
    assert sorted(last) == list(range(5, 1761))
    assert sorted(first) == list(range(6, 1761))
    return first, last


def check_windows(table):
    count = 0
    exceptions = []
    best = -1
    for k in sorted(table):
        for a in range(51, k-40, 120):
            count += 1
            l, r = (variation(table[k], b, 20) for b in (a, a+20))
            assert l+r == variation(table[k], a, 40)
            best = max(best, min(l, r))
            if l+r >= 16:
                exceptions.append((k, a, l, r))
    assert count == 12446 and best == 7
    assert exceptions == [(1008, 171, 13, 3), (1020, 51, 18, 1)]
    assert (variation(table[888], 171, 20), variation(table[888], 191, 20)) == (7, 8)
    print("Windows", count, "largest minimum", best, "combined exceptions", exceptions)


def check(single, paired, history):
    first, last = rows(paired)
    w = {}
    for line in Path(history).read_text().splitlines()[1:]:
        k, changes, _, _, _, _, word = line.split()
        assert len(word) == int(k)-1 and variation(word, 1, int(k)-2) == int(changes)
        w[int(k)] = word
    assert last == w
    print("Terminal bits compared", sum(map(len, w.values())))
    check_windows(first)
    check_windows(last)
    counts = []
    short = []
    depth = None
    for line in Path(single).read_text().splitlines():
        parts = line.split()
        if parts[:2] == ['full', '-1']:
            k, obs, signed, plain = map(int, parts[2:])
            assert obs == variation(w[k], 1, k-2) <= signed <= plain <= k-2
            counts.append((k, obs, signed, plain))
        if parts[:2] == ['fragment', '-1']:
            k, part, obs, bound = map(int, parts[2:])
            a, n = [(51, 20), (71, 20), (51, 40)][part]
            assert variation(w[k], a, n) == obs == bound
            short.append((k, part))
        if parts[:2] == ['depth', '-1']:
            depth = dict(zip(parts[2::2], map(int, parts[3::2])))
    assert [r[0] for r in counts] == list(range(5, 720))
    assert short == [(k, i) for k in range(92, 720) for i in range(3)]
    assert [sum(v) for v in list(zip(*counts))[1:]] == [24182, 24292, 24301]
    assert sum(a == b for k, a, b, c in counts) == 679
    assert max(k for k, a, b, c in counts if a != b) == 67
    assert [k for k, a, b, c in counts if b < c] == [26, 27, 31, 44, 58]
    assert (44, 6, 9, 13) in counts
    assert depth["steps"] == 166402744 and depth["jumps"] == 898061
    assert depth["necessary"] == 89213
    print("Full signed estimates", len(counts), "short estimates", len(short))
    print("All comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    if len(sys.argv) != 4:
        raise SystemExit("Usage: python3 audit_single.py single.txt paired.txt history.txt")
    check(*sys.argv[1:])
