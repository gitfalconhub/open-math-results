"""Exact independent small-seed calculation. Requires Python 3.9 or later."""
from functools import lru_cache
from itertools import combinations
from math import lcm
import json


@lru_cache(None)
def followers(state):
    moves = set()
    for i, a in enumerate(state):
        for j, b in enumerate(state):
            if i != j and a >= b:
                rest = list(state)
                if a == b:
                    del rest[i]
                else:
                    rest[i] = a-b
                moves.add(tuple(sorted(rest)))
    return moves


@lru_cache(None)
def loses(piles):
    return all(not loses(option) for option in followers(piles))


def seeds(top):
    good = bytearray([1]) + bytearray((1 << top)-1)
    yield ()
    for mask in range(1, 1 << top):
        bits = [j for j in range(top) if mask & (1 << j)]
        if all(good[mask ^ (1 << j)] for j in bits):
            piles = tuple(j+1 for j in bits)
            if loses(piles):
                good[mask] = 1
                yield piles


def simplify(values, first):
    # The word from first to the end repeats by the state test below.
    word = bytes(values[first:])
    p = (word + word).find(word, 1)
    assert 0 < p <= len(word)
    while first > 1 and values[first-1] == values[first-1+p]:
        first -= 1
    return first, p, bytes(values[:first+p])


def bit(table, k):
    a, p, v = table
    return v[k if k < a else a+(k-a)%p]


@lru_cache(None)
def stream(core):
    if not core:
        return 1, 1, bytes([0, 1])
    fixed = [stream(c) for c in followers(core)]
    period = lcm(*(s[1] for s in fixed))
    width = max(core)
    start = max([width+1] + [s[0] for s in fixed])
    values = bytearray([0])
    for n in range(1, width+1):
        values.append(loses(tuple(sorted(core + (n,)))))
    seen = {}
    while True:
        n = len(values)
        if n >= start and (n-start)%period == 0:
            # Same memory and same phase in every internal option.
            key = bytes(values[-width:])
            if key in seen:
                return simplify(values, seen[key])
            seen[key] = n
        if n>500000: raise ValueError([core,period,n])
        values.append(not any(values[n-i] for i in core)
                      and not any(bit(s, n) for s in fixed))


def additions(seed):
    pieces = [stream(c) for k in range(len(seed)+1) for c in combinations(seed, k)]
    start = max([1+max(seed, default=0)] + [s[0] for s in pieces])
    period = lcm(*(s[1] for s in pieces))
    if period>1000000: raise ValueError([seed,period])
    ans = bytearray([0])
    for n in range(1, start+period):
        ans.append(n not in seed and all(bit(s,n) for s in pieces))
    a, p, v = simplify(ans, start)
    early = [i for i in range(1,a) if v[i]]
    residues = sorted(i%p for i in range(a,a+p) if v[i])
    return dict(seed=seed, start=a, period=p, early=early, residues=residues)


if __name__ == '__main__':
    for seed in seeds(16):
        m=additions(seed)
        print(json.dumps(m,separators=(',',':')),flush=True)
