"""Count starts at odd indices from the output of strip_check.cpp.
Use Python 3.9 or later with assertions enabled.
"""
import sys


def odd_count(word, n, h):
    sites = word[:2*n:2]
    assert len(sites) == n and h >= 1
    one = '1'*h
    hits = sum(sites.startswith(one, r) for r in range(n))
    # A second count by maximal runs, with '?' counted as unproved.
    groups = sites.replace('?', '0').split('0')
    assert hits == sum(max(0, len(g)+1-h) for g in groups)
    return hits


def report(path):
    observed = {}
    with open(path) as inp:
        assert next(inp).split() == ['#', 'k', 'changes', 'budget1', 'budget11', 'F']
        for line in inp:
            k, changes, thin, wide, row = line.split()
            k = int(k)
            assert k == len(observed)+5 and set(row) <= set('01')
            assert len(thin) == len(wide) == len(row) == k-1
            assert sum(a != b for a, b in zip(row, row[1:])) == int(changes)
            assert all((a == '?' or a == b) and (b == '?' or b == c)
                       for a, b, c in zip(thin, wide, row))
            n = (k-1)//2
            observed[k] = {}
            for h in [6, 10]:
                triple = tuple(odd_count(w, n, h) for w in (thin, wide, row))
                assert triple[0] <= triple[1] <= triple[2] <= n
                observed[k][h] = triple
    assert observed
    print('Last row', max(observed))
    for h in [6, 10]:
        for K in [1, 100]:
            last = [max((k for k in observed if
                         (K*2**h+1)*observed[k][h][i] <= (K+1)*((k-1)//2)),
                        default=None) for i in range(3)]
            print('h', h, 'K', K, 'last failure for widths 1 and 11 and true word', last)
    for k in [392, 1760]:
        if k in observed:
            print('row', k, 'odd sites', (k-1)//2, observed[k])
    return observed


if __name__ == '__main__':
    report(sys.argv[1])
