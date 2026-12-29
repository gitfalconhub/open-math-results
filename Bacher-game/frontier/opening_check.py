"""Verify the charge and one-interval budgets, including nonzero test inputs.

Pass the output of fast_check.cpp as standard input. With --synthetic,
exercise arbitrary earlier readings and abstract fills separately.
"""
import sys
from itertools import product
from summarize_fast import changes

def triples(g, first):
    # Strings use zero-based subscripts. Count endings after site first.
    return sum(g[j - 2:j + 1] == '001' for j in range(first, len(g)))

def stats(stream):
    hi, sites, edges, opens, earlier = 11, 0, 0, 0, None
    divrows = 0
    bad = {20: [], 30: []}
    blunt = {20: [], 30: []}
    rates = []
    for line in stream:
        *fields, f, w = line.split()
        k, q, vf, _, diff, _, _, mixed, spill = map(int, fields)
        assert k == hi + 1 and q == k // 3
        assert len(f) == len(w) == k - 1 and changes(f) == vf
        a = 2 + k % 3
        width = k - 2*q - 2
        assert width - a == q - 4
        if earlier is None:
            # Row 12 has width = a, so no post-cutoff openings are possible.
            assert k == 12 and width == a
            g = ''
        else:
            g = earlier[2*q:]
            assert len(g) == width
        assert f[width:] == w[width:]
        hits = triples(g, a)
        assert 3 * hits <= q - 2
        vw = changes(w)
        for j in range(a, k - 1):
            if f[j - 1:j + 1] == '01' and w[j - 1:j + 1] != '01':
                assert g[j - 2:j + 1] == '001'
        used = vw + 2*hits + a
        rough = vw + 2*((q - 2) // 3) + a
        assert vf <= used <= rough
        if k % 3 == 0:
            divrows += 1
            assert spill == 0 and vf <= vw + 2
            end = g.find('10')
            if end >= 0:
                assert f[end + 1:] == w[end + 1:]
            used = rough = vw + 2
        for table, price in [(bad, used), (blunt, rough)]:
            for percent, rows in table.items():
                if 100*price >= percent*(k - 2):
                    rows.append(k)
        sites += len(f)
        edges += k - 2
        opens += hits
        rates.append((used, rough, diff, mixed, spill))
        hi, earlier = k, f
    assert hi >= 12
    print('Last row / divisible rows / sites / edges / available 001 triples')
    print(hi, divrows, sites, edges, opens)
    print('Sum of charges / coarse bounds / changed sites / mixed / spill')
    print(*map(sum, zip(*rates)))
    for name, table in [('charged', bad), ('coarse', blunt)]:
        for pct, ks in table.items():
            print(name, pct, 'percent, rows at or above / last', len(ks), max(ks, default='none'))

def words(length):
    for xs in product('01', repeat=length):
        yield ''.join(xs)

def synthetic():
    # No initialization or game is assumed. Select whole runs of g.
    # A selected run starting after a must pay the 001 test.
    checks = nonzero = tight = 0
    for n in range(3, 8):
        masks = list(words(n))
        for g in masks:
            for a in range(2, min(4, n) + 1):
                hit = triples(g, a)
                assert 3*hit <= n - a + 2
                for b in masks:
                    if any(x > y for x, y in zip(b, g)):
                        continue
                    if any(b[j] == '1' and b[j + 1] == '0' and g[j + 1] == '1'
                           for j in range(n - 1)):
                        continue
                    if any(b[j - 1:j + 1] == '01' and g[j - 2:j + 1] != '001'
                           for j in range(a, n)):
                        continue
                    for w in masks:
                        f = ''.join(max(x, y) for x, y in zip(w, b))
                        assert changes(f) <= changes(w) + 2*hit + a
                        left = changes(f[a - 1:]) + int(w[a - 1]) + int(f[-1])
                        right = changes(w[a - 1:]) + int(f[a - 1]) + int(w[-1]) + 2*hit
                        assert left <= right
                        checks += 1
                        nonzero += f != w
                        if b.count('01') + int(b[0]) <= 1:
                            cost = changes(f) - changes(w) + int(b[0]) + int(b[-1])
                            assert cost <= 2
                            tight += changes(f) == changes(w) + 2
    print('Synthetic tests / output changed / two extra changes in one-interval tests')
    print(checks, nonzero, tight)

if __name__ == '__main__':
    if sys.argv[1:] == ['--synthetic']:
        synthetic()
    elif not sys.argv[1:]:
        stats(sys.stdin)
    else:
        raise SystemExit('Use --synthetic or supply the direct table on standard input')
