"""Finite checks for the common last-update estimate.

Feed the output of fast_check.cpp, or use --packing for the abstract
endpoint count. No part of the Lean proof uses the output here.
"""
import sys


def variation(z):
    return sum(a != b for a, b in zip(z, z[1:]))


def peak_difference(f, w):
    """Maximum of V(f) - V(w) over all contiguous windows."""
    best = current = 0
    for i in range(1, len(f)):
        current = max(0, current + (f[i] != f[i-1]) - (w[i] != w[i-1]))
        best = max(best, current)
    return best


def gate(A, T, x):
    # A is indexed from zero, T from one. Site zero is omitted
    # from the direct output. Retain x=2 conservatively.
    return x >= 2 and A[x-2:x+1] == "010" and (x == 2 or T[x-3] == "1")


def direct(lines):
    F = {}
    last = 11
    stats = [0] * 4
    max_matches = 0
    failures = {30: None, 25: None, 20: None, 15: None}
    maximum = 0
    for line in lines:
        k, q, val, _, _, _, _, _, _, f, w = line.split()
        k, q = int(k), int(q)
        assert last + 1 == k and q == k//3 and len(f) == len(w) == k-1
        last = k
        assert set(f + w) <= set("01") and variation(f) == int(val)
        assert variation(f) <= variation(w) + 4 + 2*(k//12)
        F[k] = f
        if k < 26:
            continue
        if k % 3 == 0:
            A = F[k-1][q-1:2*q+1]
            cost = 2 * gate(A, F[k-2], A.rfind("10")+1)
        elif k % 3 == 1:
            G, A, T = F[k-1][2*q-1:], F[k-2][q-1:], F[k-3]
            hits = sum(G[j-1:j+1] == "00" and A[j-2:j+1] == "010"
                       and T[j-3] == "1" for j in range(4, q))
            cost = 2 + 2*min((q+1)//4, 1+hits, (variation(A[3:q])+6)//4)
        else:
            stats[0] += 1
            U = F[k-3][q-1:]
            assert len(U) == 2*q-1
            x = U.rfind("1")+1
            rare = x <= q+1 and gate(U, F[k-4], x)
            stats[1] += rare
            stats[2] += rare and x == 2
            G, A, T = F[k-1][2*q-1:], F[k-2][q-2:], F[k-3]
            hits = sum(G[j-1:j+1] == "00" and A[j-2:j+1] == "010"
                       and T[j-5] == "1" for j in range(8, q))
            max_matches = max(max_matches, hits)
            stats[3] += hits == 0
            cost = 4 + 2*(k//12)
            if not rare:
                cost = min(cost, 6 + 2*hits)
        assert peak_difference(f, w) <= cost <= 4 + 2*(k//12)
        maximum = max(maximum, cost)
        for percent in failures:
            if 100*(variation(w)+cost) >= percent*(k-2):
                failures[percent] = k
    assert last >= 26
    print("through", last, "class 2, tail passes, boundary passes, no matches", *stats)
    print("maximum class 2 matches", max_matches, "maximum price", maximum)
    print("last failures by percent", failures)


def starts(n, prev=()):
    yield prev
    for j in range(1 if not prev else prev[-1]+2, n+1):
        if prev and j >= 5 and j-prev[-1] < 3:
            continue
        yield from starts(n, prev + (j,))


def feasible(v, cut):
    # Positions 1..cut are in the prefix. Charge crossing gaps
    # there too. A shortfall after the cut is tested by scheduling
    # the earliest compatible selected site between each two starts.
    if sum(5 <= a <= cut and b-a == 3 for a, b in zip(v, v[1:])) > 1:
        return False
    prev = 0
    for a, b in zip(v, v[1:]):
        if a <= cut or a < 5:
            continue
        prev = max(prev+4, a+2)
        if prev >= b:
            return False
    return True


def packing():
    accepted = rejected = tight = 0
    for n in range(8, 23):
        for v in starts(n):
            late = [a for a in v if a >= 5]
            good = all(4*(j-i+1) <= b-a+6
                       for i, a in enumerate(late)
                       for j, b in enumerate(late) if i <= j)
            for cut in range(n+1):
                if not feasible(v, cut):
                    rejected += 1
                    continue
                assert good and len(v) <= 2 + n//4
                accepted += 1
                tight += len(v) == 2 + n//4
    print("packing cases", accepted, "filtered", rejected, "meet integer cap", tight)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require assertions")
    if sys.argv[1:] == ["--packing"]:
        packing()
    elif len(sys.argv) == 1:
        direct(sys.stdin)
    else:
        raise SystemExit("use --packing or read fast_check output from stdin")
