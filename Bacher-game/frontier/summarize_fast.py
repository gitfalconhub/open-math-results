"""Summarize consecutive rows produced by fast_check.cpp, starting at k = 12."""
import sys

def changes(word):
    return sum(a != b for a, b in zip(word, word[1:]))

def show(stream):
    hi = 11
    totals = [0] * 9
    bad = {30: [], 20: [], 15: []}
    for line in stream:
        *data, f, old = line.split()
        k, q, flips, cost, diff, drops, paid, lit, side = map(int, data)
        assert k == hi + 1 and q == k // 3 and len(f) == len(old) == k - 1
        assert set(f + old) <= set('01') and f[-2*q:] == old[-2*q:]
        assert changes(f) == flips and changes(old[-2*q:]) == cost
        assert diff == sum(a != b for a, b in zip(f, old))
        assert f.count('10') == drops and 0 <= paid <= drops
        assert all(a >= b for a, b in zip(f, old))
        hi = k
        for rate, hits in bad.items():
            if 100 * cost >= rate * (2*q - 1):
                hits.append(k)
        values = (k - 1, 2*q, 2*q - 1, cost, flips, diff, paid, lit, side)
        totals = [a + b for a, b in zip(totals, values)]
    assert hi >= 12
    print('Last row', hi)
    print('All sites, suffix sites, suffix edges, suffix changes, all changes,')
    print('new sites, drops using previous row, mixed signals, west signals')
    print(*totals)
    for rate, hits in bad.items():
        print('Last row at or above', rate, 'percent', max(hits, default='none'))

if __name__ == '__main__':
    show(sys.stdin)
