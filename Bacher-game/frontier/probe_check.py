"""Cross-check the two samplers. Python 3.9+, no external dependencies."""
import hashlib
from pathlib import Path
from sys import argv


def pair(a, b):
    # Count the forced moves through the final tie by quotient blocks.
    steps = 0
    while b:
        quotient, r = divmod(a, b)
        steps += quotient
        a, b = b, r
    return int(steps % 2 == 0)


def main(first, second):
    raw = Path(first).read_bytes()
    assert raw == Path(second).read_bytes()
    rows = [line.split() for line in raw.decode("ascii").splitlines()]
    assert len(rows) == 280
    width, reversed_rows = [], []
    samples = 0
    for p, (index, word) in enumerate(rows, 1):
        assert int(index) == p and len(word) == 2*p and set(word) <= set("01")
        assert all(word[i] != word[p+i] for i in range(p))
        for k in range(1, p+1):
            if p % k:
                continue
            samples += 1
            d = p//k
            def bit(r):
                return int(word[(d*r) % (2*p)])
            if all(bit(r) != pair(k, r) for r in range(1, 2*k+1)):
                reversed_rows.append((d, k))
            if k < 2 or k % 2 == 0 or bit(0):
                continue
            r = 1
            while r < k and bit(r) == r%2 and bit(-r) == 1-r%2:
                r += 1
            width.append((r-1, d, k))
    print("Agreed on", sum(len(s) for _, s in rows), "bits in", len(rows), "rows")
    print("SHA-256", hashlib.sha256(raw).hexdigest())
    print("Factorizations D*k through 280:", samples)
    nontrivial = [dk for dk in reversed_rows if dk[1] > 1]
    print("Exact reversals at k > 1:", len(nontrivial))
    print("Largest k with exact reversal:", max(k for d,k in reversed_rows))
    print("Cases with k >= 6:", sorted(dk for dk in reversed_rows if dk[1] >= 6))
    print("Largest strip width at odd k > 1:", max(width)[0])
    print("Cases of width at least 2 as (width, D, k):", sorted(w for w in width if w[0] >= 2))
    assert (6, 3) in reversed_rows
    assert (23, 9) not in reversed_rows
    assert sorted(w for w in width if w[0] >= 2) == [(2,25,9),(3,9,15),(3,23,9)]


if __name__ == "__main__":
    main(*argv[1:])
