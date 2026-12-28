#!/usr/bin/env python3
"""Check the variation criterion on the two independently generated sample files."""
import argparse
from math import gcd, isqrt
from pathlib import Path


def require(test, *detail):
    if not test:
        raise ValueError(detail)


def read_table(path):
    result = {}
    for line in path.read_text().splitlines():
        name, bits = line.split()
        k = int(name)
        require(k > 0 and k not in result and len(bits) == 2*k and set(bits) <= {"0", "1"}, name)
        result[k] = [int(x) for x in bits]
    require(result and set(result) == set(range(1, max(result) + 1)), path)
    return result


def two_piles(k, r):
    # Single subtractions toggle the outcome. Ending at a zero pile gives P.
    steps = 0
    while r:
        steps += k//r
        k, r = r, k%r
    return steps%2 == 0


def changes(xs):
    return sum(x != y for x, y in zip(xs, xs[1:]))


def inspect(k, row):
    # Includes odd composite indices. Powers with exponent -1 are used only on units.
    require(all(row[r] + row[r+k] == 1 for r in range(k)), k, "toggle")
    units = [r for r in range(1, k) if gcd(r, k) == 1]
    marks = [r for r in units if two_piles(k, r) == r%2]
    require(marks == [r for r in units if pow(r, -1, k)%2 == 0], k, "marks")
    marked = set(marks)
    w = changes([1-r%2 for r in marks])
    require(w == sum((b-a)%2 for a, b in zip(marks, marks[1:])), k, "gaps")
    v = changes(row[1:k])
    bad = [r for r in marks if row[r] == r%2]
    lifted = sorted(r if r%2 else r+k for r in bad)
    direct = [r for r in range(1, 2*k, 2) if gcd(r, k) == 1 and two_piles(k, r) and row[r]]
    require(lifted == direct, k, "successful residues")
    require(w <= v + 2*len(direct), k, "variation")
    a = sum(r in marked and r+1 in marked for r in range(1, k-1))
    b = sum(row[r] == 1-r%2 and row[r+1] == r%2 for r in range(1, k-1))
    require(a <= b + 2*len(direct), k, "adjacency")
    return k, v, w, len(direct), a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moves", type=Path)
    parser.add_argument("rows", type=Path)
    parser.add_argument("--csv", type=Path, help="save one line per odd index greater than one")
    args = parser.parse_args()
    rows = read_table(args.rows)
    require(rows == read_table(args.moves), "the two samples differ")
    data = [inspect(k, rows[k]) for k in sorted(rows) if k > 1 and k%2]
    if args.csv:
        args.csv.write_text("k,V,W,successes,A,B\n" +
                            "".join(",".join(map(str, record)) + "\n" for record in data))
    primes = [rec for rec in data if all(rec[0]%j for j in range(2, 1+isqrt(rec[0])))]
    print("input rows", len(rows), "odd indices > 1", len(data))
    print("odd primes", len(primes))
    print("primes with V >= W", [k for k,v,w,h,a,b in primes if v >= w])
    print("primes with B >= A", [k for k,v,w,h,a,b in primes if b >= a])
    block = [x for x in primes if x[0] >= 37]
    if block:
        print("prime interval", block[0][0], block[-1][0], "count", len(block))
        print("min (W-V, prime)", min((w-v,k) for k,v,w,h,a,b in block))
        print("min (A-B, prime)", min((a-b,k) for k,v,w,h,a,b in block))
        top = max(block, key=lambda rec: rec[1]/rec[0])
        print("largest V/p", str(top[1]) + "/" + str(top[0]))
        print("last (p,V,W,successes,A,B)", block[-1])


if __name__ == "__main__":
    main()
