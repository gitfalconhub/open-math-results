"""Small independent checks for the Bacher pair-density note. Python 3.9+."""

from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod


def outcome(x, y):
    """Direct two-pile move recursion. Zero records the periodic endpoint."""
    if y == 0:
        return 1
    sign = 1
    while x != y:
        if y > x:
            y -= x
        else:
            x -= y
        sign = -sign
    return -sign  # one more move deletes one copy


@lru_cache(None)
def row(x):
    return tuple(outcome(x, y) for y in range(2 * x))


def f(x, y):
    r = row(x)
    return r[y % len(r)]


def prime_powers(d):
    p = 2
    while p * p <= d:
        if d % p == 0:
            q = 1
            while d % p == 0:
                d //= p
                q *= p
            yield p, q
        p += 1
    if d > 1:
        yield d, d


def small_projection(h, d, r):
    """Right side of the prime-power identity, iterated on unit classes."""
    if d % 2 == 0:
        return 0
    t = gcd(r, h)
    h, r = h // t, r // t
    sign = 1
    if r % 2 == 0:
        r += d * h
        sign = -1
    terms = [(sign, r)]
    for p, q in prime_powers(d):
        if h % p == 0:
            continue
        multipliers = ((1, pow(q // p, -1, 2*h)), (1, pow(q, -1, 2*h)), (-1, p))
        terms = [(s * a, (r * b) % (2*h)) for s, r in terms for a, b in multipliers]
    return sum(s * f(h, r) for s, r in terms)


def numerator(d):
    return 0 if d % 2 == 0 else 3 ** len(list(prime_powers(d)))


def check_projection():
    tests = 0
    for h in range(1, 18):
        for d in range(1, 46):
            # Use a single direct game table per modulus.
            game = row(h*d)
            for r in range(2 * h):
                v = sum(game[r::2*h])
                assert v == small_projection(h, d, r), (h, d, r, v)
                assert abs(v) <= numerator(d)
                if d > 4 or d % 2 == 0:
                    assert 5 * abs(v) <= 3 * d
                tests += 1
            row.cache_clear()
    # Check parity after removing common factors, including X = 1.
    for x in range(1, 72):
        for y in range(1, 2*x, 2):
            if gcd(x, y) == 1:
                inv = pow(y, -1, 2*x)
                assert (f(x, y) == 1) == ((inv <= x) == (x % 2 == 0))
    # Equality examples in Ho2ru's three-lift exception, and the 4/5 bound.
    assert [f(33, 1 + 22*j) for j in range(3)] == [-1]*3
    assert [f(33, -1 + 22*j) for j in range(3)] == [1]*3
    assert [f(35, -2 + 14*j) for j in range(5)].count(1) == 4
    return tests


def check_covariance():
    tests = 0
    for x in range(1, 46):
        for z in range(1, 46):
            g = gcd(x, z)
            u, v = x // g, z // g
            direct = sum(f(x, y) * f(z, y) for y in range(2*lcm(x, z)))
            crt = sum(small_projection(g, u, r) * small_projection(g, v, r)
                      for r in range(2*g))
            assert direct == crt
            assert abs(direct) <= 2*g*numerator(u)*numerator(v)
            tests += 1
    return tests


def check_periods():
    tests = 0
    exact_two = exact_odd = irredundant = 0
    for k in range(1, 5):
        for seed in combinations(range(1, 14), k):
            period = 2*lcm(*seed)
            bits = [all(f(x, y) > 0 for x in seed) for y in range(period)]
            assert bits[0] and all(not bits[x] for x in seed)
            for p, _ in prime_powers(period):
                smaller = period // p
                assert any(bits[y] != bits[(y+smaller) % period] for y in range(period))
            success = sum(bits)
            if len({x & (-x) for x in seed}) == k:
                assert success * 2**k == period
                exact_two += 1
            if all(x % 2 == 1 for x in seed) and prod(seed)*2 == period:
                assert success * 2**k == prod(x+1 for x in seed) + prod(x-1 for x in seed)
                exact_odd += 1
            q = [x // gcd(x, lcm(*(seed[:i]+seed[i+1:]))) for i, x in enumerate(seed)]
            if min(q) > 1:
                assert success * 2**k * prod(q) <= period * prod(u+numerator(u) for u in q)
                irredundant += 1
            tests += 1
    print("Distinct valuations, coprime odd, and irredundant checks", exact_two, exact_odd, irredundant)
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Residue-class projection checks", check_projection())
    print("Direct two-row correlation checks", check_covariance())
    print("Seeds with full pair period checked", check_periods())
