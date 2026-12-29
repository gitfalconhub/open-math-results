"""Check the two-word extremum by run selection and by binary arithmetic.

For game input, use stdout of fast_check.cpp. The upper word at the
common time q comes from the preceding line's earlier sample unless
k is a multiple of 3, in which case its final value is already read at q.
For the first line k=12 the separate twin export supplies the missing row.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import re


def variation(z, n):
    return bin(z ^ (z >> 1)).count("1") - (z >> (n-1))


def mask(left, right):
    return (1 << right) - (1 << left)


def runs(word):
    return [m.span() for m in re.finditer("1+", word)]


def choose(v, blocks, allowed, n):
    # Positions are zero-based. Each half-open run tests its two neighbors.
    out, price = v, variation(v, n)
    for a, b in blocks:
        if a in allowed and not v & mask(max(0, a-1), b+1):
            out |= mask(a, b)
            price += 1 + bool(a)
    assert variation(out, n) == price
    return price


def extremal(maximum=7):
    # Exhaust *all* guards that matter, i.e. on starts after the head.
    # The upper word must end with a zero. An optional extra bit can
    # follow each chosen block even if the next upper block is selected.
    count = branches = 0
    for n in range(1, maximum+1):
        for pre in product("01", repeat=n-1):
            blocks = runs("".join(pre) + "0")
            for gate in product((0, 1), repeat=sum(a > 0 for a, b in blocks)):
                g = iter(gate)
                keep = [(a, b) for a, b in blocks if not a or next(g)]
                # Three choices per eligible run. Skip, fill, fill and extend.
                options = [0]
                for a, b in keep:
                    options = [x | extra for x in options
                               for extra in (0, mask(a, b), mask(a, b+1))]
                for v in range(1 << n):
                    price = choose(v, blocks, {a for a, b in keep}, n)
                    assert price == max(variation(v | z, n) for z in options)
                    count += 1
                    branches += len(options)
    print("Binary problems and choices through length", maximum, count, branches)


def game(fast, twin):
    with twin.open() as f:
        eleven = next(t[1] for t in map(str.split, f) if t[0] == "11")
    prev_v = prev_f = eleven
    last = {}
    prices = {}
    bound = {}
    counts = Counter()
    for line in fast.read_text().splitlines():
        ik, iq, *_, end, early = line.split()
        k, q = int(ik), int(iq)
        assert q == k//3 and k == len(prices)+12
        assert len(early) == len(end) == k-1
        assert len(prev_v) == len(prev_f) == k-2
        assert set(early+end) <= {"0", "1"}
        upper = (prev_v if k%3 else prev_f)[2*q:]
        assert upper == prev_f[2*q:]
        blocks = runs(upper)
        allow = {s for s, t in blocks if s < 2+k%3 or upper[s-2] == "0"}
        price = choose(int(early[::-1], 2), blocks, allow, k-1)
        assert variation(int(end[::-1], 2), k-1) <= price
        for i in [30, 24, 20, 15]:
            if 100*price >= i*(k-2):
                last[i] = k
        prices[k] = price
        prev_v, prev_f = early, end
        if k%2 == 0:
            continue
        need = []
        for r in range(1, k):
            try:
                inverse = pow(r, -1, k)
            except ValueError:
                continue
            if inverse % 2 == 0:
                need.append(r)
        required = sum((a-b) % 2 for a, b in zip(need, need[1:]))
        lower = max(0, (required-price+1)//2)
        success = sum(int(end[r-1]) == r%2 for r in need)
        assert lower <= success
        bound[k] = lower
        counts.update(rows=1, positive=int(lower > 0), lower=lower,
                      successes_on_marked_sites=success)
    print("Game range", min(prices), max(prices))
    print("Last rows reaching each percentage of edges", last)
    print("Odd-row checks", dict(counts))
    print("Odd primes without a positive guarantee",
          [k for k in bound if not bound[k] and all(k%d for d in range(2, k))])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fast", type=Path)
    parser.add_argument("twin", type=Path)
    args = parser.parse_args()
    extremal()
    game(args.fast, args.twin)
