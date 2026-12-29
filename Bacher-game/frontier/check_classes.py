"""Finite checks of the exact mark accounting. No failure of the
infinite family is assumed. This script certifies no asymptotic rate.
"""
from functools import lru_cache
from math import gcd
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(maxsize=500000)
def loss(state):
    # A loss has no losing option. Omit zero heaps after subtraction.
    for i, h in enumerate(state):
        for j, g in enumerate(state):
            if i == j or h > g:
                continue
            rest = state[:j] + state[j+1:]
            option = tuple(sorted(rest+(g-h,))) if h < g else rest
            if loss(option):
                return False
    return True


def pair(m, y):
    return int(loss(tuple(sorted((m, y)))))


def tail(k, y):
    return int(loss((1, 2, 4*k, 4*(2*k*(1+(k+2)//3)+y))))


def row(k):
    F = [None]+[tail(k, y) for y in range(1, 2*k+1)]
    P = [None]+[pair(k, y) for y in range(1, 2*k+1)]
    for y in range(1, k+1):
        assert F[y]+F[y+k] == P[y]+P[y+k] == 1
    return P, F


def count(k):
    P, F = row(k)
    # All possible positive common divisors, with both step parities
    # where allowed. Sample a full cycle, permitting nonunit sites.
    stats = [0]*7
    for b in range(1, k+1):
        if k % b:
            continue
        m = k//b
        G = [None]+[pair(m, y) for y in range(1, m+1)]
        V = [None]+[F[b*y] for y in range(1, m+1)]
        assert all(G[y] == P[b*y] for y in range(1, m+1))
        marked = [y for y in range(1, m) if G[y] == y%2]
        errors = sum(V[y] != 1-y%2 for y in marked)
        agree = sum(V[y] == G[y] for y in range(1, m+1))
        stats[0] += 1
        stats[1] += len(marked)
        stats[2] += sum(gcd(y,m) > 1 for y in marked)
        for q in range(1, 2*m+1):
            if gcd(q, m) != 1:
                continue
            h = 2*m if q%2 else m
            ys = [1+(k+b*q*j-1)%(2*k) for j in range(h)]
            assert len(set(ys)) == h
            u = sum(P[y] and F[y] for y in ys)
            assert u == (agree if q%2 else errors)
            stats[3+q%2] += 1
        for a in range(1,m):
            prev = 0
            gaps = cost = flips = 0
            for t in range(a,m):
                if t > a:
                    flips += sum(F[j] != F[j+1] for j in range(b*(t-1), b*t))
                if t in marked:
                    cost += V[t] != 1-t%2
                    if prev:
                        gaps += (t-prev)%2
                    prev = t
                assert gaps <= flips + 2*cost
                stats[5] += 1
                stats[6] += gaps
    return stats


if __name__ == "__main__":
    sys.setrecursionlimit(12000)
    rows = [count(k) for k in range(5, 32)]
    totals = list(map(sum, zip(*rows)))
    print("Divisors, marks, nonunit marks, even/odd cycles, intervals, gap incidences")
    print(*totals)
