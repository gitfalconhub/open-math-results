"""Exact divisor maxima by gcd class, giving finite survivor tests for Erdos #647.

Python 3.8+. The optional --csv output records the maxima and extremizers.
"""

import argparse
import csv
from itertools import combinations, product
from math import gcd, isqrt, prod


WHEEL = ((2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))
W = prod(p**e for p, e in WHEEL)


def unused_primes(limit):
    """Any longer nonempty tail would already have product exceeding limit."""
    out, minimum, p = [], 1, 15
    while minimum <= limit:
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            out.append(p)
            minimum *= p
        p += 2
    return out


def maxima(limit):
    tail = [(p, 0) for p in unused_primes(limit)]
    rows = {}
    for choice in product(*(range(e + 1) for _, e in WHEEL)):
        fixed_num, fixed_tau, flexible = 1, 1, []
        for (p, cap), exp in zip(WHEEL, choice):
            if exp < cap:
                fixed_num *= p**exp
                fixed_tau *= exp + 1
            else:
                flexible.append((p, exp))
        mandatory = len(flexible)
        free = flexible + tail
        best, witness = 0, 0

        def visit(i, max_exp, num, tau):
            nonlocal best, witness
            if i >= mandatory and (tau > best or (tau == best and num < witness)):
                best, witness = tau, num
            if i == len(free):
                return
            prime, need = free[i]
            for e in range(1, max_exp + 1):
                num *= prime
                if num > limit:
                    break
                if e >= need:
                    visit(i + 1, e, num, tau * (e + 1))

        if fixed_num <= limit:
            visit(0, limit.bit_length(), fixed_num, fixed_tau)
        d = prod(p**e for (p, _), e in zip(WHEEL, choice))
        rows[d] = best, witness
    return rows


def shifts(d, upper):
    """Count k in [1,upper] with gcd(k,W)=d, using inclusion-exclusion."""
    if upper <= 0:
        return 0
    bound = upper // d
    primes = [p for p, _ in WHEEL if (W // d) % p == 0]
    return sum((-1)**len(sub) * (bound // prod(sub))
               for size in range(len(primes) + 1) for sub in combinations(primes, size))


def last_shift(d, upper):
    q = upper // d
    while q > 0 and gcd(q, W // d) != 1:
        q -= 1
    return max(q, 0) * d


def direct(limit):
    tau = [0] * (limit + 1)
    for a in range(1, limit + 1):
        for m in range(a, limit + 1, a):
            tau[m] += 1
    rows = dict.fromkeys(maxima(1), (0, 0))
    for m in range(1, limit + 1):
        d = gcd(W, m)
        if tau[m] > rows[d][0]:
            rows[d] = (tau[m], m)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--csv")
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    rows = maxima(args.limit)
    if args.direct:
        assert rows == direct(args.limit)
        for d, (tau, _) in rows.items():
            cap = max(tau - 3, 0)
            hits = [k for k in range(1, cap + 1) if gcd(W, k) == d]
            assert (len(hits), max(hits, default=0)) == (shifts(d,cap),last_shift(d,cap))
    lines = []
    for d, (tau, m) in sorted(rows.items()):
        co = shifts(d, tau - 3)
        last = last_shift(d, tau - 3)
        lines.append((d, tau, m, co, last))
    if args.csv:
        with open(args.csv, "w", newline="") as out:
            writer = csv.writer(out)
            writer.writerow(("gcd", "max_tau", "least_extremizer", "shift_count", "last_shift"))
            writer.writerows(lines)
    max_tau = max(r[1] for r in lines)
    significant = sum(r[3] for r in lines)
    horizon = max(r[4] for r in lines)
    print(f"X={args.limit} global_max={max_tau} global_cutoff={max(0,max_tau-3)}")
    print(f"shift_count={significant} largest listed shift={horizon} gcd classes={len(lines)}")
    for d, tau, m, _, last in lines:
        if last == horizon and last:
            print(f"top class={d} extremizer={m} tau={tau} n=m+k={m+last} "
                  f"actual_wheel_violation={m+last<=args.limit and (m+last)%W==0}")


if __name__ == "__main__":
    main()
