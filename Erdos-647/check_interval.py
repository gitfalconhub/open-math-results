"""Replay a finite exclusion for Erdős #647 with Python's standard library."""
from collections import Counter
from math import isqrt
import json

# The open interval starts at the endpoint in the December 1 project notes.
LOW = 10**22 + 10**18
HIGH = LOW + 10**10
WHEEL = 720720


def small_divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def make_wheel():
    """A pair (d,k) rules out n = k mod d when n-k > d²."""
    rules = []
    for d in range(1, 313):
        if WHEEL % d:
            continue
        count = len(small_divisors(d))
        for k in range(1, 2 * count - 2):
            rules.append((d, k))
    return rules


def check_wheel(rules, low):
    """Verify each rule and mark all residue classes that it excludes."""
    covered = bytearray(WHEEL)
    for d, k in rules:
        divisors = set(small_divisors(d))
        assert WHEEL % d == 0 and 0 < k < low
        assert low - k > d*d and 2 * len(divisors) > k + 2
        # For m=n-k, both e and m/e divide m for every e | d.
        # The two groups are disjoint since e <= d < m/d.
        for residue in range(k % d, WHEEL, d):
            covered[residue] = 1
    return [r for r, flagged in enumerate(covered) if not flagged]


def primes_upto(limit):
    return [p for p in range(2, limit + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def find_witness(n, primes, max_shift):
    for k in range(1, max_shift + 1):
        m = n - k
        remaining = m
        divisors = [1]
        for p in primes:
            if remaining % p:
                continue
            prior = tuple(divisors)
            power = 1
            while remaining % p == 0:
                remaining //= p
                power *= p
                divisors.extend(d * power for d in prior)
            # remaining is coprime to every prime removed so far.
            count = len(divisors) * (2 if remaining > 1 else 1)
            if count >= k + 3:
                if len(divisors) < k + 3:
                    divisors.extend(d * remaining for d in tuple(divisors))
                return k, divisors[:k + 3]
    return None


def check_witness(n, k, divisors):
    """Verify the raw integers independently of how factors were found."""
    m = n - k
    assert 0 < k < n and len(set(divisors)) >= k + 3
    assert all(d > 0 and m % d == 0 for d in divisors)
    # Then m + tau(m) >= n-k + (k+3) = n+3.


def run():
    if not __debug__:
        raise RuntimeError("Run without -O to keep certificate checks enabled.")
    residues = check_wheel(make_wheel(), LOW)
    assert residues == [0, 360360]
    quick = primes_upto(47)
    extended = primes_upto(2000)
    histogram = Counter()
    for residue in residues:
        first = LOW + 1 + (residue - (LOW + 1)) % WHEEL
        for n in range(first, HIGH + 1, WHEEL):
            proof = find_witness(n, quick, 40) or find_witness(n, extended, 120)
            if proof is None:
                raise RuntimeError(f"Unresolved candidate {n}.")
            k, divisors = proof
            check_witness(n, k, divisors)
            histogram[k] += 1
    tested = sum(histogram.values())
    assert tested == HIGH // 360360 - LOW // 360360
    return dict(lower_exclusive=LOW, upper_inclusive=HIGH,
                total=HIGH-LOW, wheel_eliminations=HIGH-LOW-tested,
                individually_checked=tested, qualifying_integers=0,
                exclusions_by_shift=dict(sorted(histogram.items())))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
