#!/usr/bin/env python3
"""Bounded cross-check of RowInterrupt and RowCauses. Standard library only."""
import sys
from math import gcd, isqrt
from pathlib import Path
from collections import defaultdict


def require(ok, *facts):
    if not ok:
        raise ValueError(facts)


def main():
    trace, direct = map(Path, sys.argv[1:])
    samples = {int(k): list(map(int, bits)) for k, bits in
               (line.split() for line in direct.read_text().splitlines())}
    records = defaultdict(list)
    strict_events = [0,0]
    descents, wide_even = 0, 0
    specials = []
    sites = 0
    tests = 0
    first = {}
    for line in trace.read_text().splitlines():
        k, r, t, cause, hits, outcome = map(int, line.split())
        require(1 <= r < k and len(records[k]) == r-1, k, r)
        require(t%2 == outcome == samples[k][r], k, r, "final bit")
        require((t >= 2) == (cause > 0) == (hits > 0), k, r, "time")
        require(not (cause & 4) or t%2 == 1, k, r, "H")
        require(0 <= t <= 2*k+2, k, r)
        sites += 1
        records[k].append((t, cause))
    require(records and set(records) == set(range(3, max(records)+1)), "incomplete")
    stats = []
    for k, times in sorted(records.items()):
        require(len(times) == k-1, k, "row size")
        row = samples[k]
        edges, matches = set(), set()
        for r, ((a, mc), (b, m)) in enumerate(zip(times, times[1:]), 1):
            tests += 1
            if a>b and a>=2:
                descents += 1
                if a>=b+2 and not a%2:
                    wide_even += 1
                    require(mc==2, k, r, "even descent")
                if mc==5:
                    specials.append((k,r,a,mc,b,m))
                    require(a==b+1 and (b==1 or m & 2), k, r, "double mask")
            if a<b and b>=2 and a%2 != b%2:
                require(not (m & 2) and (m & 1 or (b%2 and m & 4)), k, r, "cause")
                require(m == (4 if b%2 else 1), k,r,"source at final rise")
                strict_events[b%2] += 1
                for typ, good in [("even previous", b%2==0),
                                  ("odd mixed", b%2==1 and m & 4),
                                  ("odd only previous", b%2==1 and not (m & 4))]:
                    if good:
                        first.setdefault(typ, (k,r,a,mc,b,m))
            left = b<a and a%2 != r%2
            right = a<b and b%2 == r%2 and (b==1 or
                    (not (m & 2) and (m & 1 or (b%2==1 and m & 4))))
            if left or right:
                edges.add(r)
            if row[r] == 1-r%2 and row[r+1] == r%2:
                matches.add(r)
        require(matches <= edges, k, "necessary edge test")
        if k%2 == 0:
            continue
        marked = {r for r in range(1,k) if gcd(r,k)==1 and pow(r,-1,k)%2==0}
        adjacent = {r for r in marked if r+1 in marked}
        if adjacent - edges:
            require(any(row[r]==r%2 for r in marked), k, "miss")
        if all(k%d for d in range(2, isqrt(k)+1)):
            stats.append((k,len(adjacent),len(matches),len(edges),len(adjacent-edges)))
    print("indices from 3 through", max(records), "sites", sites, "edges", tests)
    print("first (k, r, left time, left mask, right time, right mask)", first)
    print("strict differing-parity rises with time >= 2, even and odd", strict_events)
    print("descents with left time >= 2, wide even, mask 5 examples", descents, wide_even, specials)
    print("odd primes",len(stats))
    print("primes with no edge witness", [k for k,a,b,c,x in stats if not x])
    print("primes with candidate count >= adjacent marks", [k for k,a,b,c,x in stats if c>=a])
    print("primes >= 37 with 4*candidate count >= k",
          [k for k,a,b,c,x in stats if k>=37 and 4*c>=k])
    print("selected (p, A, B, candidate count, uncovered marked edges)")
    for record in stats:
        if record[0] in (19,31,37,41,47,59,101,107,127):
            print(*record)


if __name__ == "__main__":
    main()
