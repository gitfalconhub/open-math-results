"""Exact finite exclusion in (10**30, 10**30+10**14] for Erdős #647."""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import json

START = 10**30
STOP = START + 10**14
W = 360360
K_MAX = 64
P_MAX = 1009
BLOCK = 1_000_000


def primes_through(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def divisors_of(n):
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in reversed(small) if d*d != n]


def check_initial_wheel():
    divs = divisors_of(W)
    tau = {d:len(divisors_of(d)) for d in divs}
    assert START - K_MAX > W*W
    survivors = [r for r in range(W) if all(
        2*tau[gcd(r-k, W)] <= k+2 for k in range(1,K_MAX+1))]
    if survivors != [0]:
        raise ValueError(f"Unexpected allowed residues: {survivors}")
    return tau


def sieve_progressions(tau, primes):
    """The indices t with q | W*t-k are exactly one class mod q."""
    strikes = []
    for k in range(1, K_MAX+1):
        d = gcd(k, W)
        if 4*tau[d] <= k+2:
            continue
        for q in primes:
            if W % q == 0:
                continue
            if (d*q)**2 >= START-k:
                raise ValueError("Complement bound failed")
            # d*q | m=W*t-k. The divisors of d*q and their complements
            # in m are disjoint, since d*q < sqrt(m).
            strikes.append((q, (k * pow(W, -1, q)) % q))
    return strikes


def search(primes, strikes):
    first, last = START // W + 1, STOP // W
    finalists = []
    for base in range(first, last+1, BLOCK):
        size = min(BLOCK, last-base+1)
        flags = bytearray([1])*size
        for q, residue in strikes:
            off = (residue-base) % q
            count = (size + q-1-off)//q
            flags[off::q] = bytes(count)
        pos = flags.find(1)
        while pos >= 0:
            finalists.append(W*(base+pos))
            pos = flags.find(1, pos+1)
    return finalists


def lower_bound_certificate(n, k, primes):
    m = n-k
    x = m
    factor_powers = []
    for p in primes:
        if x % p:
            continue
        e = 0
        while x % p == 0:
            e += 1
            x //= p
        factor_powers.append([p,e])
    known = 1
    for p,e in factor_powers:
        known *= e+1
    cofactor_bound = 1 if x == 1 else 2
    if x > 2 and pow(2, x-1, x) != 1:
        cofactor_bound = 3 if isqrt(x)**2 == x else 4
    if known * cofactor_bound <= k+2:
        return None
    return dict(n=n, k=k, powers=factor_powers, rest=x, lower=known*cofactor_bound)


def check_certificate(c):
    m = c['n']-c['k']
    factors=c['powers']
    seen=set()
    prod=1
    lower=1
    for p,e in factors:
        assert p not in seen and e>0 and p>=2
        assert all(p%d for d in range(2,isqrt(p)+1))
        prod*=p**e
        lower*=e+1
        seen.add(p)
    x=c['rest']
    assert x>=1 and prod*x==m and gcd(prod,x)==1
    if x != 1:
        if x%2 == 1 and pow(2,x-1,x) != 1:
            lower*=3 if isqrt(x)**2==x else 4
        else:
            lower*=2
    assert lower == c['lower'] and lower>c['k']+2


def main():
    if not __debug__:
        raise RuntimeError('Run without -O; the checker uses assertions.')
    primes=primes_through(P_MAX)
    tau=check_initial_wheel()
    strikes=sieve_progressions(tau,primes)
    finalists=search(primes,strikes)
    certificates=[]
    for n in finalists:
        for k in range(1, K_MAX+1):
            c=lower_bound_certificate(n,k,primes)
            if c:
                check_certificate(c)
                certificates.append(c)
                break
        else:
            raise ValueError(f"Unresolved integer {n}")
    count=STOP//W-START//W
    hardest=max(certificates, key=lambda c:c['k'],default=None)
    output=dict(start_exclusive=START,stop_inclusive=STOP,integers=STOP-START,
                multiples=count,multiples_removed_by_sieve=count-len(finalists),finalists=len(finalists),
                rejected_by_shift=dict(sorted(Counter(c['k'] for c in certificates).items())),
                latest_rejection=hardest,solutions=0)
    Path(__file__).with_name('certificates.json').write_text(json.dumps(certificates))
    Path(__file__).with_name('result.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(output,indent=2))


if __name__=='__main__':
    main()
