#!/usr/bin/env python3
"""Small regression checks for the angle lemmas. Standard library only.

The image of the unknown phase is specified by congruences at the primes
used in each individual fixture. This tests the formulas on finite data.
It does not prove the global profinite claims.
"""
from math import gcd


def sign(x, y):
    """Count each legal move singly, including final equal-heap deletion."""
    total = 1
    while x != y:
        if x < y:
            x, y = y, x
        x -= y
        total += 1
    return 1 if total % 2 == 0 else -1


def odd_lift(a, n):
    assert n % 2 == 1
    u = a % n
    return u if u % 2 else u+n


def exceptional():
    count = 0
    cases = set()
    for a in range(-11, 12):
        for b in range(1, 9):
            if not a or gcd(a, b) != 1:
                continue
            for n in range(3, 160, 2):
                if n <= abs(a) or gcd(n, a*b) != 1:
                    continue
                # Phase is n modulo 2b and b/a modulo n. These congruences
                # have coprime moduli. v is its odd representative modulo 2n.
                v = odd_lift(b * pow(a, -1, n), n)
                k = (b-a) * pow(n, -1, 2*b) % (2*b)
                if k == 0 and a < 0:
                    k = 2*b
                cases.add('0' if k == 0 else '2b' if k == 2*b else
                          'b+' if k == b and a > 0 else 'b-' if k == b else
                          'below' if k < b else 'above')
                R = pow(v, -1, 2*n)
                assert R*b == a+k*n
                positive = k > b or (k == b and a > 0)
                assert (sign(n,v) > 0) == positive
                count += 1
    assert len(cases) == 6
    return count


def mixed():
    orbits, points = 0, 0
    for p in [2,3,5,7,11]:
        for q in [3,5,7,11]:
            for w in [1,3,5,7,9]:
                if p == q or gcd(w,p*q) != 1:
                    continue
                A = p
                while A % (w*q) != 1:
                    A *= p
                e = 1
                while (A-1) % q**(e+1) == 0:
                    e += 1
                for more in [1,2]:
                    u = w*q**(e+more)
                    gap = 2*w*q**e
                    for R0 in [1, 2*u-1, odd_lift(2,u)]:
                        points_here = {odd_lift(R0*pow(A,i,u),u) for i in range(q**more)}
                        expected = set(range(R0 % gap, 2*u, gap))
                        assert points_here == expected
                        assert all(0 < z < 2*u and z % 2 == 1 for z in points_here)
                        assert any(z < u for z in points_here)
                        assert any(z > u for z in points_here)
                        # For p = 2 the normalized phase is even. Check
                        # both parities for all points, including odd p.
                        for z in points_here:
                            V = pow(z, -1, 2*u)
                            assert (sign(u, V) > 0) == (z > u)
                            assert (sign(u, V+u) > 0) == (z < u)
                        orbits += 1
                        points += len(points_here)
    return orbits, points


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('exceptional cases', exceptional())
    print('mixed orbit counts and grid points', mixed())
