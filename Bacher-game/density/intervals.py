"""Independent finite checks for intervals.md, using only Python 3.9+."""

from itertools import product
from math import gcd, lcm, prod
from check import f, numerator, row


def check_four():
    tested = 0
    for m in product(range(1, 9), repeat=4):
        # Shifts depend on all the indices, including repeated moduli.
        b = (m[1], m[1]-m[0], -m[3], m[3]-m[2])
        period = 2*lcm(*m)
        a = tuple(gcd(m[i], lcm(*(m[:i]+m[i+1:]))) for i in range(4))
        q = tuple(d//t for d, t in zip(m, a))
        base = lcm(*a)
        assert prod(a) % (base*base) == 0
        assert period == 2*base*prod(q)
        assert all(gcd(base//t, u) == 1 for t, u in zip(a, q))
        assert all(gcd(q[i], q[j]) == 1 for i in range(4) for j in range(i))
        rows = [row(d) for d in m]
        direct = sum(prod(r[(z+s) % len(r)] for r, s in zip(rows, b))
                     for z in range(period))
        by_class = sum(prod(sum(f(d, z+s+2*base*j) for j in range(u))
                            for d, s, u in zip(m, b, q))
                       for z in range(2*base))
        assert direct == by_class
        assert abs(direct) <= 2*base*prod(numerator(u) for u in q)
        tested += 1
    return tested


def check_short_pairs():
    tested = 0
    for start, size in ((1, 12), (8, 19), (26, 27), (103, 27), (187, 64)):
        interval = range(start, start+size)
        for dmax in (1, 2, 3, 4, 8):
            kernel = {(z, u): sum(f(d, z)*f(d+u, z+u) for d in range(1, dmax+1)
                                  if 1 <= d+u <= dmax)
                      for z in interval for u in range(1-dmax, dmax)}
            energy = sum(k*k for k in kernel.values())
            expanded = sum(f(d, z)*f(d+u, z+u)*f(e, z)*f(e+u, z+u)
                           for z, u in kernel
                           for d in range(1, dmax+1) if 1 <= d+u <= dmax
                           for e in range(1, dmax+1) if 1 <= e+u <= dmax)
            assert energy == expanded
            for offset in range(min(size, 9)):
                members = set()
                for i in range(size):
                    x = start + (i+offset) % size
                    if all(f(y, x) == 1 for y in members):
                        members.add(x)
                n = len(members)
                q = sum(0 < z-y <= dmax for y in members for z in members)
                w = {y: sum(f(d, y) for d in range(1, dmax+1) if y+d in members)
                     for y in range(start-dmax, start+size)}
                assert q == -sum(w[y] for y in members)
                direct = sum(v*v for v in w.values())
                transformed = sum(k for (z, u), k in kernel.items()
                                  if z in members and z+u in members)
                assert direct == transformed
                assert q*q <= n*direct
                assert direct*direct <= (n+2*q)*energy
                assert (n+2*q)*((size+dmax-1)//dmax) >= n*n
                tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Ordered four-row CRT checks", check_four())
    print("Translated-interval identities and bounds", check_short_pairs())
