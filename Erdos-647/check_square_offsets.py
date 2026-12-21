"""Check square-offset necessary conditions and finite searches for Erdős #647.

All tests use integer arithmetic and the standard library. Run without Python -O.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import json

WHEEL = 360360
CUTOFF = 97821
OFFSET = 360
PRIME_BUDGET = OFFSET + 2


def small_baseline():
    tau = [0] * (CUTOFF + 1)
    for d in range(1, len(tau)):
        for n in range(d, len(tau), d):
            tau[n] += 1
    high = 0
    valid = []
    for n in range(1, len(tau)):
        if high <= n + 2:
            valid.append(n)
        high = max(high, n + tau[n])
    assert valid == [1, 2, 3, 4, 5, 6, 8, 10, 12, 24]


def check_base_wheel():
    """Each elimination supplies 2*tau(d) distinct divisors of n-k."""
    modulus = 2 * WHEEL
    alive = bytearray([1]) * modulus
    for d in range(1, 313):
        if modulus % d:
            continue
        divisors = [v for v in range(1, d + 1) if d % v == 0]
        for k in range(1, 2 * len(divisors) - 2):
            # d|n-k; for every e|d both e and (n-k)/e divide n-k.
            # n-k>d² makes all partners greater than d.
            assert CUTOFF + 1 - k > d*d
            for residue in range(k % d, modulus, d):
                alive[residue] = 0
    assert [i for i, flag in enumerate(alive) if flag] == [0, WHEEL]


def compatible_offsets():
    """Cross-check the square residues by both direct enumeration and CRT."""
    rows = set(range(-500, -200)) | set(range(201, 501))
    possible = {(-t*t) % WHEEL for t in range(WHEEL)}
    first = {r for r in rows if r % WHEEL in possible}
    for m in (8, 9, 5, 7, 11, 13):
        squares = {t*t % m for t in range(m)}
        rows = {r for r in rows if -r % m in squares}
    assert first == rows
    return sorted(rows)


def tail_forms():
    """Enumerate |t| = C or C*p^e by tau(t²) <= 362 and congruences.

    Since 360360 | t²+360, 4|t, 3|t and 5|t. Their minimum
    contribution to tau(t²) is 5*3*3=45. Two different extra primes
    would contribute another 3*3, exceeding 362. If p exists, its
    exponent e therefore satisfies 45*(2e+1) <= 362.
    """
    forms = {e: [] for e in range(4)}
    for a in range(2, 21):
        for b in range(1, 12):
            for c in range(1, 12):
                # The stated ranges cover all options: 41*3*3 > 362
                # and 5*25*3 > 362 exclude a>=20 and b or c>=12.
                C = 2**a * 3**b * 5**c
                base = (2*a+1)*(2*b+1)*(2*c+1)
                for e in range(4):
                    if base*(2*e+1) > PRIME_BUDGET:
                        continue
                    if e == 0:
                        if (C*C + OFFSET) % WHEEL == 0:
                            forms[e].append(C)
                        continue
                    # At 2,3,5, divisibility already holds. The remaining
                    # factors 7,11,13 do not divide 360 and therefore not t.
                    if all(any(((C * pow(x, e, q))**2 + OFFSET) % q == 0
                               for x in range(1, q)) for q in (7, 11, 13)):
                        forms[e].append(C)
    return {e: sorted(cs) for e, cs in forms.items()}


@lru_cache(maxsize=None)
def all_primes(high):
    table = bytearray([1]) * (high + 1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(high) + 1):
        if table[p]:
            size = (high - p*p) // p + 1
            table[p*p::p] = bytes(size)
    return [p for p, bit in enumerate(table) if bit]


def primes_between(start, stop):
    """Inclusive segmented sieve, including 'start' if prime."""
    assert 2 <= start <= stop
    table = bytearray([1]) * (stop - start + 1)
    for p in all_primes(isqrt(stop)):
        first = max(p*p, (-start % p) + start)
        if first <= stop:
            table[first-start::p] = bytes((stop-first)//p + 1)
    return (start+i for i, bit in enumerate(table) if bit)


def exclusion(t):
    """Find explicit distinct divisors for some m=n-k with m+tau(m)>n+2."""
    n = t*t + OFFSET
    for prime_limit, shifts in [(59, 40), (2003, 120), (100003, 160)]:
        for k in range(1, min(shifts + 1, n)):
            m = n - k
            remainder = m
            divisors = [1]
            for prime in all_primes(prime_limit):
                if remainder % prime:
                    continue
                before = list(divisors)
                power = prime
                while remainder % prime == 0:
                    remainder //= prime
                    divisors.extend(x*power for x in before)
                    power *= prime
                if len(divisors)*(1+(remainder > 1)) >= k+3:
                    partners = [x*remainder for x in divisors] if remainder > 1 else []
                    proof = (divisors + partners)[:k+3]
                    assert len(set(proof)) == k+3
                    assert all(0 < x <= m and m % x == 0 for x in proof)
                    return k
    raise RuntimeError(f"Unresolved t={t} n={n}")


def test_family(coefficients, exp, low, high):
    count_primes = count_eligible = 0
    shifts = Counter()
    for p in primes_between(low, high):
        count_primes += 1
        if WHEEL % p == 0:
            continue  # p is outside {2,3,5}, and 7,11,13 cannot divide t.
        for c in coefficients:
            t = c * p**exp
            if (t*t + OFFSET) % WHEEL == 0:
                count_eligible += 1
                shifts[exclusion(t)] += 1
    return dict(prime_interval=[low, high], primes=count_primes,
                candidate_pairs=count_eligible, greatest_shift=max(shifts),
                rejected=sum(shifts.values()))


def run():
    if not __debug__:
        raise RuntimeError("Use Python without -O for certificate checks.")
    small_baseline()
    check_base_wheel()
    offsets = compatible_offsets()
    forms = tail_forms()
    print(json.dumps(dict(
        offsets_plusminus_201_to_500=offsets,
        offset_360_coefficients_by_extra_prime_exponent=forms,
        smooth_exclusion_shift={t: exclusion(t) for t in forms[0]},
        quadratic_t=test_family(forms[2], 2, 2, 10**7),
        linear_t=test_family(forms[1], 1, 10**10, 10**10+10**6-1)
    ), indent=2))


if __name__ == "__main__":
    run()
