"""Separate, small check for the halving step. Run with Python 3.9+."""
from functools import cache
from itertools import combinations

T, Q = 1024, 6720
seed = (1, 2, 4, 8, 16)
cap = (1 << Q) - 1

@cache
def children(s):
    moves = set()
    for i, j in combinations(range(len(s)), 2):
        rem = s[:j] + s[j+1:]
        diff = s[j] - s[i]
        moves.add(tuple(sorted(rem + (diff,))) if diff else rem)
    return moves

@cache
def losing(s):
    return not any(losing(t) for t in children(s))

def solve(moves, must, may, length, offset):
    # Low bits up to offset-1 are already fixed. Propagate in both
    # directions between the two bounds until the whole interval closes.
    down, up = must, may
    mask = ((1 << length) - 1) ^ ((1 << offset) - 1)
    while True:
        lo, hi = must, may
        for a in moves:
            lo &= ~((up << a) & mask)
            hi &= ~((down << a) & mask)
        if (down, up) == (lo, hi):
            return lo, hi
        down, up = lo, hi

@cache
def row(s):
    sub = [row(t) for t in children(s)]
    init = sum(losing(tuple(sorted(s+(x,)))) << x for x in range(1, 17))
    ok = (1 << T) - (1 << 17)
    must = may = cap
    for pre, low, high in sub:
        ok &= ~pre
        may &= ~low
        must &= ~high
    allowed = init | (ok & ~((1 << 17)-1))
    pre, alt = solve(s, allowed, allowed, T, 17)
    if pre != alt:
        raise ValueError("Prefix not determined")
    # Bits 0..15 store the incoming boundary of a whole period.
    start = end = pre >> (T-16)
    while True:
        lo, hi = solve(s, (must << 16) | start, (may << 16) | end, Q+16, 16)
        new = start & (lo >> Q), end | (hi >> Q)
        if new == (start, end):
            return pre, lo >> 16, hi >> 16
        start, end = new

pre, low, high = (1 << T)-1, cap, cap
for size in range(1,6):
    for core in combinations(seed, size):
        p, l, h = row(core)
        pre &= p
        low &= l
        high &= h
if low != high or bin(low).count('1') != 113:
    raise ValueError("Unexpected periodic classes")
failures = {}
for x in range(1,T):
    if x not in seed and ((pre >> x) ^ (low >> ((x-T)%Q))) & 1:
        failures[x] = (pre >> x) & 1
if failures != dict.fromkeys([32,160,224,256,288,320,352,384,448],1) | {608:0}:
    raise ValueError(failures)
print("Five-pile seed:", row.cache_info().currsize, "cores, 113 classes, 10 exceptions including x = 32")
for r in (329024,1437824,1888064,1954688):
    lifts = [((r+2882880*i)//2)%Q for i in range(2)]
    passed = [(low >> ((j-T)%Q)) & 1 for j in lifts]
    if passed != [int(r == 1954688)]*2:
        raise ValueError((r, lifts, passed))
    print(r, "half-residues", lifts, "pass bits", passed)
print("PASS")
