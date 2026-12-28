"""Recheck the scaled rotation witnesses with the ordinary Python recurrence.

Run with Python 3.9+. Read PairData.lean and pair_census.py from the
same directory as this file or supply the frontier source directory.
The Lean checker does not read the output of this program.
"""
from collections import Counter
from math import gcd, lcm
from pathlib import Path
from re import findall
import sys


def main(folder):
    sys.path.insert(0, str(folder))
    from pair_census import stream, play, bit

    source = (folder / "PairData.lean").read_text(encoding="utf-8")
    rows = [tuple(map(int, row.split(","))) for row in findall(r"⟨([0-9,]+)⟩", source)]
    assert len(rows) == 1571
    expected = {(k, m) for k in range(2, 83) for m in range(1, k) if play(k, m)}
    primitive = {(k // gcd(k, m), m // gcd(k, m)) for k, m in expected}
    verified = {}
    offsets = Counter()

    for k, m, start, period, _, witness in rows:
        if not witness:
            continue
        assert (k, m) in primitive and (k, m) not in verified
        row = stream((m, k))
        assert row[0] <= start <= witness and row[1] == period
        assert witness > k and bit(row, witness) and play(k, witness) and play(m, witness)
        D = lcm(2 * k, 2 * m)
        for offset in range(75):
            x = witness + offset
            if not (bit(row, x) and play(k, x) and play(m, x)):
                continue
            failure = next(((a, t) for a in (k, m) for t in (1, 2)
                            if not play(3 * a, 3 * x + t * D)), None)
            if failure is not None:
                verified[k, m] = (x, *failure)
                offsets[offset] += 1
                break
        else:
            raise AssertionError((k, m, witness))

    assert set(verified) == primitive and (len(primitive), len(expected)) == (1047, 1685)
    assert offsets[0] == 949 and max(offsets) == 74
    print("Primitive good pairs", len(primitive), "Good pairs", len(expected))
    print("Original witnesses", offsets[0], "Later witnesses", len(verified) - offsets[0],
          "Largest offset", max(offsets))
    print("Largest offset cases",
          [(k, m, n, verified[k, m]) for k, m, _, _, _, n in rows
           if n and verified[k, m][0] - n == max(offsets)])


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent)
