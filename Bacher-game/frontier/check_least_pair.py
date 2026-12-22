#!/usr/bin/env python3
"""Finite checks for the least pair with no larger multiple extension.

Run with Python 3.8+ and assertions enabled. This is a bounded numerical
check. See least-pair.md for the induction taking the six row windows to
all positive multiples and for prior work on the pair (7,12).
"""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def direct(heaps):
    """Original multiset rules, including deletion when two values agree."""
    if len(heaps) == 1:
        return True
    for i, j in combinations(range(len(heaps)), 2):
        a, b = heaps[i], heaps[j]
        child = heaps[:j] + heaps[j+1:]
        if b > a:
            child = tuple(sorted(child + (b-a,)))
        if direct(child):
            return False
    return True


def P(*heaps):
    return direct(tuple(sorted(heaps)))


def hereditary(*heaps):
    assert len(set(heaps)) == len(heaps)
    return all(P(*sub) for size in range(1, len(heaps)+1)
               for sub in combinations(heaps, size))


def forced_pair(a, b):
    """Separate pair evaluator based on the number of forced moves."""
    moves = 1
    while a != b:
        if a < b:
            a, b = b, a
        a -= b
        moves += 1
    return moves % 2 == 0


def rows(max_b, last):
    """Separate row calculation, ordered by the sum of the two fixed heaps."""
    table = {}
    for total in range(2, 2*max_b+1):
        for a in range(max(1, total-max_b), total//2+1):
            b = total-a
            row = bytearray(last+1)
            if a == b:
                child = [False] + [forced_pair(a, n) for n in range(1, last+1)]
            else:
                child = table[tuple(sorted((a, b-a)))]
            for n in range(1, b):
                row[n] = table[tuple(sorted((a, n)))][b]
            row[b] = not (forced_pair(a, b) or child[b])
            for n in range(b+1, last+1):
                row[n] = not (child[n] or row[n-a] or row[n-b])
            table[a,b] = row
    return table


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    last = 88
    table = rows(12, last)
    checks = 0
    for (a, b), row in table.items():
        assert P(a, b) == forced_pair(a, b)
        for n in range(1, last+1):
            assert row[n] == P(a, b, n), (a, b, n)
            checks += 1
    print('Independent triple comparisons', checks)
    print('b  a:k denotes least multiplier k for the P pair (a,b)')
    count, largest, no_hit = 0, 0, []
    for b in range(2, 13):
        witnesses = []
        for a in range(1, b):
            if not hereditary(a, b):
                continue
            count += 1
            ks = [k for k in range(2, last//b+1) if hereditary(a, b, k*b)]
            via_rows = [k for k in range(2, last//b+1)
                        if forced_pair(a, k*b) and forced_pair(b, k*b)
                        and table[a,b][k*b]]
            assert ks == via_rows
            if ks:
                witnesses.append(f'{a}:{ks[0]}')
                largest = max(largest, ks[0]*b)
            else:
                witnesses.append(f'{a}:none-through-{last}')
                no_hit.append((a, b))
        print(f'{b:2d}', ' '.join(witnesses) or 'no P pairs')
    assert count == 38 and largest == 88 and no_hit == [(7, 12)]
    assert hereditary(7, 12, 26)
    assert not P(7, 12, 24)
    print('P pairs', count, 'largest needed witness', largest)
    print('All subsets pass at (7,12,26)')
    print('Matching 12-bit windows at 18..29 and 42..53')
    for a,b in [(1,1), (1,2), (2,3), (2,5), (5,7), (7,12)]:
        row = table[a,b]
        assert row[18:30] == row[42:54]
        print((a,b), ''.join(map(str, row[18:30])))
    row = table[7,12]
    block = row[18:42]
    assert row[17] != row[41]
    assert all(block != block[p:]+block[:p] for p in range(1,24))
    residues = [n % 24 for n in range(18,42) if row[n]]
    assert 0 not in residues
    print('P residues of the triple row from n=18', sorted(residues))
    print('Distinct bits at 17 and 41', row[17], row[41])
    print('No nontrivial rotation preserves the 24-bit block')


if __name__ == '__main__':
    main()
