"""Off-grid full admission periods for the pair {3*k, 10*k}.

Python 3.9+ with assertions. No packages or proof files needed. All early
positions are computed by literal multiset moves. The subsequent recurrence
is certified by a repeated state of the whole small Euclidean chain.
"""

from functools import lru_cache
from itertools import combinations
from math import lcm

ROWS = ((1, 1), (1, 2), (1, 3), (3, 4), (3, 7), (3, 10))


@lru_cache(None)
def loses(state):
    for i, x in enumerate(state):
        for y in state[:i]:
            other = state[:i] + state[i+1:]
            child = tuple(sorted(other + (x-y,))) if x > y else other
            if loses(child):
                return False
    return True


def p(*heaps):
    return loses(tuple(sorted(heaps)))


def good(k, n):
    return all(p(*s) for size in (1, 2, 3)
               for s in combinations((3*k, 10*k, n), size))


def prime_divisors(m):
    q = 2
    while q*q <= m:
        if m % q == 0:
            yield q
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        yield m


def certify(k, r):
    # On the residue n = k*q + r, a pair with fixed heap k*x has
    # period 2*x in q. Representatives are always positive.
    low = int(r == 0)
    pairs = {x: [p(k*x, k*i+r) for i in range(low,low+2*x)]
             for x in (1, 3, 10)}
    rows = {ab: [False]*low for ab in ROWS}
    admissions = [False]*low
    seen = {}
    q = low
    while True:
        if q >= low+10:
            # This is the state just before processing q. All later
            # triple evaluations have n greater than both fixed heaps.
            key = (q % 60, tuple(tuple(rows[a,b][-b:]) for a,b in ROWS))
            if key in seen:
                start = seen[key]
                period = q-start
                break
            seen[key] = q
        n = k*q+r
        bits = {x: table[(q-low) % (2*x)] for x, table in pairs.items()}
        for a,b in ROWS:
            line = rows[a,b]
            if n <= k*b:
                hit = p(k*a,k*b,n)
            else:
                child = bits[1] if a == b else rows[tuple(sorted((a,b-a)))][q]
                hit = not (child or line[q-a] or line[q-b])
            line.append(hit)
            if q < 32:
                assert hit == p(k*a,k*b,n)
        admitted = bits[3] and bits[10] and rows[3,10][q]
        admissions.append(admitted)
        if q < 32 and n > 10*k:
            assert admitted == good(k,n)
        q += 1

    def at(j):
        assert j >= low
        return admissions[j if j < start else start+(j-start) % period]

    return start, period, at


def check(k):
    assert p(3*k,10*k)
    certs = [certify(k,r) for r in range(k)]
    start = max(k*s+r for r,(s,_,_) in enumerate(certs))
    clock = k*lcm(*(period for _,period,_ in certs))

    def at(n):
        q,r = divmod(n,k)
        return certs[r][2](q)

    def is_period(shift):
        return all(at(n) == at(n+shift) for n in range(start,start+clock))

    period = clock
    for q in prime_divisors(clock):
        while period % q == 0 and is_period(period // q):
            period //= q
    assert is_period(period)
    assert all(not is_period(period // q) for q in prime_divisors(period))
    onset = 1 + max((n for n in range(10*k+1,start)
                     if at(n) != at(n+period)),default=10*k)
    accepted = sorted(n % period for n in range(onset,onset+period) if at(n))
    witness = next((n for n in range(onset,onset+period)
                    if at(n) and all(not at(n+period//q)
                                     for q in prime_divisors(period))),None)
    shorter = next((n for n in range(onset,onset+period)
                    if at(n) and not at(n+60*k)),None)
    print(f"k={k} state repeats (q_start, lag) {[(s,t) for s,t,_ in certs]}")
    print(f"  least period {period}, onset {onset}, {len(accepted)} admitted classes")
    if shorter is not None:
        print(f"  prime-shift witness {witness}, 60k fails at {shorter} and {shorter+60*k}")
    else:
        print(f"  prime-shift witness {witness}, 60k is a period")
    if k == 3:
        assert (period,onset,len(accepted)) == (1080,108,103)
    if k == 6:
        assert (period,onset,len(accepted)) == (2160,215,181)
    if k == 11:
        assert (period,onset,len(accepted)) == (15840,557,1387)
        for j in range(3):
            assert at(607+5280*(j+1)) and not at(607+5280*(j+1)+2640)
            assert at(227+3960*(j+1)) and not at(227+3960*(j+1)+1320)
    if k == 2:
        assert (period,onset)==(240,42)
        assert accepted == [0,27,36,51,63,80,89,99,116,120,147,156,169,171,183,200,219,236]
        assert at(41) and not at(281)
        assert at(169) and not any(at(169+j) for j in (120,80,48))
        print("  accepted residues",accepted)
    return period,onset


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for scale in (1,2,3,6,11):
        check(scale)
