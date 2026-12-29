"""Finite arithmetic check for the five-inverse tests. Python 3.10+.

This does not compute any four-pile outcome. It compares the direct
modular test with grouped legal moves on two heaps, and independently
checks that the four-site coverage and the candidate heaps are distinct.
"""
from math import gcd, isqrt


def marked(k, z):
    return 0 < z < k and gcd(k, z) == 1 and pow(z, -1, k) % 2 == 0


def grouped(k, z):
    if not 0 < z < k:
        return False
    a, b, parity = k, z, 0
    while b:
        steps, rem = divmod(a, b)
        parity ^= steps & 1
        a, b = b, rem
    return a == 1 and (parity == 0) == (z % 2 == 1)


def packet(k, n, test):
    u = k // 2
    return (k % 4 == 3 and n >= 3 and n % 2 == 1 and
            (4*n + 16)**2 <= 2*(k+1) and (u // n) % 2 == 1 and
            test(u, n) and all(test(k, d) for d in range(2*n-2, 2*n+2)))


def heap(k, d):
    return 4 * (2*k*(k+1) + d + (k if d % 2 == 0 else 0))


def check(limit):
    count, rows, multi = 0, 0, 0
    first = first_multi = first_free = None
    for k in range(7, limit+1, 4):
        flags = []
        seen = set()
        bands = set()
        for n in range(3, (isqrt(2*(k+1))-16)//4 + 1, 2):
            flag = packet(k, n, marked)
            assert flag == packet(k, n, grouped)
            if not flag:
                continue
            flags.append(n)
            if first is None:
                first = k, n
            if first_free is None and (k+1) % (4*n):
                first_free = k, n
            for d in range(2*n-2, 2*n+2):
                assert 0 < d < k and d-1 not in bands
                bands.add(d-1)
                extra = heap(k, d)
                assert extra > 4*k and extra not in seen
                seen.add(extra)
        if flags:
            rows += 1
        if len(flags) >= 2:
            multi += 1
            if first_multi is None:
                first_multi = k, flags
        count += len(flags)
    print("limit, packets, occupied rows, multiple rows", limit, count, rows, multi)
    print("first", first)
    print("first with 4n not dividing K+1", first_free)
    print("first multiple", first_multi)


if __name__ == "__main__":
    check(50_000)
