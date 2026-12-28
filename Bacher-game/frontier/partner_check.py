"""Check two independently generated Bacher row files and merge prime indices.

Run with Python 3.9+ and assertions enabled. See partners.md for the samplers.
No primality assumption on the large CRT representative is made.
"""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
from sys import argv


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def pair(a, b):
    # Count the actual subtractions, including deletion at equality.
    steps = 0
    while a and b:
        if a >= b:
            a -= b
        else:
            b -= a
        steps += 1
    return steps % 2 == 0


def check(first, second):
    raw = Path(first).read_bytes()
    assert raw == Path(second).read_bytes()
    lines = raw.decode("ascii").splitlines()
    assert len(lines) == 500
    rows = {}
    for k, line in enumerate(lines, 1):
        name, row = line.split()
        assert int(name) == k and len(row) == 2*k and set(row) <= set("01")
        assert all(row[i] != row[i+k] for i in range(k))
        rows[k] = row
    print("Matched bits", sum(map(len, rows.values())))
    print("SHA-256", sha256(raw).hexdigest())
    witnesses = {}
    total = 0
    for k in range(3, 500, 2):
        v = rows[k]
        both = [r for r in range(1, k, 2) if gcd(r, k) == 1 and v[r] == v[-r] == "1"]
        if k == 3:
            assert not both
            continue
        assert both, k
        total += len(both)
        r = min(both)
        assert pair(k, r) != pair(k, 2*k-r)
        s = r if pair(k, r) else 2*k-r
        assert s % 2 and gcd(k, s) == 1 and v[s] == "1"
        q = 2*k*(k+1)+s
        assert q >= 2*k*k+k+1 and q % 2 and gcd(k, q) == 1
        assert v[q % (2*k)] == "1" and pair(k, q)
        witnesses[k] = (r, s, q)
    assert len(witnesses) == 248 and total == 6321
    print("Odd indices 5 through 499", len(witnesses))
    print("Pairs of reflected residues", total)
    print("Largest least witness (r,k)", max((r, k) for k, (r, _, _) in witnesses.items()))
    print("Small mirrors", [(k, witnesses[k][0]) for k in range(5, 18, 2)])
    primes = [k for k in witnesses if prime(k)]
    assert len(primes) == 93
    print("Prime indices", len(primes))
    # Oddness is already fixed. Add each new congruence modulo its prime.
    a, m = 1, 2
    for k in primes:
        _, s, _ = witnesses[k]
        assert gcd(k, m) == 1
        j = next(i for i in range(k) if (a+i*m) % k == s % k)
        a, m = a+j*m, m*k
    assert 0 < a < m and gcd(a, m) == 1
    for k in primes:
        assert a % (2*k) == witnesses[k][1] and m % (2*k) == 0
        assert rows[k][a % (2*k)] == "1" and pair(k, a % (2*k))
    print("Common prime-index congruence q = a mod m")
    print("a", a)
    print("m", m)
    print("Minimum sufficient q from the row bound", max(2*k*k+k+1 for k in primes))
    small = [5, 7, 9, 11, 13, 17]
    start = 2*max(small)**2+max(small)+1
    q = next(q for q in range(start, 100000) if prime(q) and all(
        rows[k][q % (2*k)] == "1" and pair(k, q) for k in small))
    print("One common prime partner for", small, "is", q)
    print("Last heap", 4*q)


if __name__ == "__main__":
    check(*argv[1:])
