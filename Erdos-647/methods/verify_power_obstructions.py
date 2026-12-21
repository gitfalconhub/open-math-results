"""Exact finite certificates for the propositions in Power-neighborhoods.md."""
from math import gcd, isqrt

M = 360360
BASELINE = 97821
MODULI = (8, 9, 5, 7, 11, 13)


def tau(n):
    return sum(1 if d*d == n else 2 for d in range(1, isqrt(n) + 1) if n % d == 0)


def prove_small_baseline():
    counts = [0] * (BASELINE + 1)
    for d in range(1, BASELINE + 1):
        for m in range(d, BASELINE + 1, d):
            counts[m] += 1
    largest = 0
    hits = []
    for n in range(1, BASELINE + 1):
        if largest <= n + 2:
            hits.append(n)
        largest = max(largest, n + counts[n])
    assert hits == [1, 2, 3, 4, 5, 6, 8, 10, 12, 24]


def prove_base_congruence():
    W = 2*M
    classes = bytearray([1]) * W
    for d in range(1, 313):
        if W % d:
            continue
        for k in range(1, 2*tau(d) - 2):
            # d | n-k and n-k>d² give two disjoint divisors per divisor of d.
            assert BASELINE + 1 - k > d*d
            for residue in range(k % d, W, d):
                classes[residue] = 0
    assert [i for i, alive in enumerate(classes) if alive] == [0, M]


def compatible(h, radius):
    rows = list(range(-radius, radius+1))
    for q in MODULI:
        power_residues = {pow(t, h, q) for t in range(q)}
        rows = [r for r in rows if -r % q in power_residues]
    direct = {pow(t, h, M) for t in range(M)}
    assert rows == [r for r in range(-radius, radius+1) if -r % M in direct]
    return rows


def prime_cover(r, p, shifts):
    image = {(pow(t, 12, p) + r) % p for t in range(p)}
    assert image == shifts
    for k in shifts:
        assert M % k == 0 and gcd(p, k) == 1
        assert tau(p*k) == 2*tau(k)
        assert 2*tau(p*k) > k+2 and BASELINE+1-k > (p*k)**2
    return sorted(image)


def main():
    if not __debug__:
        raise RuntimeError("Do not use Python -O.")
    prove_small_baseline()
    prove_base_congruence()
    r3 = compatible(3, 90)
    assert r3 == [-64, -27, -8, -1, 0, 1, 8, 27, 64]
    r12 = compatible(12, 2079)
    assert r12 == [-2016, -1, 0, 2015, 2079]
    exceptions = {k for k in range(1, 60) if 4*tau(k) > k+2}
    assert exceptions == {1,2,3,4,5,6,8,9,10,12,16,18,20,24}
    # For a <= -4 or a >= 3 the first gap between successive cubes exceeds 24.
    bad_anchors = sorted({a for a in range(-3, 3) for b in range(a+1, 4)
                          if b**3-a**3 in exceptions})
    assert bad_anchors == [-2,-1,0]
    print('Cubes, offsets through 90 after the base congruence:', r3)
    print('Twelfth powers, offsets through 2079 after the base congruence:', r12)
    print('r=2015, forced shifts mod 19:', prime_cover(2015,19,{1,2,8,12}))
    print('r=2079, forced shifts mod 17:', prime_cover(2079,17,{1,4,5,6,9}))
    print('Cube anchors with a split shift above its divisor budget:', bad_anchors)
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
