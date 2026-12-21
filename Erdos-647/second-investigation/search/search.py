"""Exact simultaneous primitive-cofactor screen in a fixed 2-adic stratum."""
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json

PRIMES_TO_47 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
W = prod(PRIMES_TO_47) * 16 * 9 * 5
FIRST = 3_141_592_653
SHIFTS = (1, 2, 3, 4, 5, 6, 8, 9)
LIMIT = 10009
BLOCK = 4_000_000
HERE = Path(__file__).resolve().parent


def small_primes():
    sieve = bytearray(b'\1') * (LIMIT + 1)
    for p in range(2, isqrt(LIMIT) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    return [p for p in range(2, LIMIT + 1) if sieve[p]]


def search(first, count):
    offset = W
    stride = 2 * W
    strikes = []
    for p in small_primes():
        if stride % p:
            inv = pow(stride, -1, p)
            strikes.extend((p, (k-offset)*inv % p) for k in SHIFTS)
    assert all(W % (k * prod(p for p in PRIMES_TO_47 if k % p == 0)) == 0 for k in SHIFTS)
    assert all(4*sum(k % d == 0 for d in range(1,k+1)) > k+2 for k in SHIFTS)
    assert (stride*first + offset) // max(SHIFTS) - 1 > LIMIT**2
    removed = Counter()
    finalists = []
    stage1 = 0
    for a in range(first, first+count, BLOCK):
        size = min(BLOCK, first+count-a)
        sieve = bytearray(b'\1') * size
        for p, residue in strikes:
            off = (residue-a) % p
            sieve[off::p] = bytes((size+p-1-off)//p)
        idx = sieve.find(1)
        while idx >= 0:
            t = a + idx
            n = W*(2*t+1)
            stage1 += 1
            for k in SHIFTS:
                q = n//k - 1
                # A failed Fermat test proves compositeness. A nonsquare composite
                # has at least four divisors. The square case is retained for exact checks.
                if pow(2, q-1, q) != 1 and isqrt(q)**2 != q:
                    removed[k] += 1
                    break
            else:
                finalists.append(t)
            idx = sieve.find(1, idx+1)
    return dict(first=first, count=count, wheel=W, shifts=SHIFTS, limit=LIMIT,
                residue_sieve_survivors=stage1, fermat_rejections=dict(sorted(removed.items())),
                finalists=finalists)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=FIRST)
    parser.add_argument('--count', type=int, default=1_000_000_000)
    parser.add_argument('--output', type=Path, default=HERE/'sieve.json')
    args=parser.parse_args()
    result=search(args.first,args.count)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result, separators=(',',':')))
