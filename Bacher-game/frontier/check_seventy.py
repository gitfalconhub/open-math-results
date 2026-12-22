"""Independent labeled-pile recurrence for the 3,4,24 certificate.

The three coordinates stay in their slots, even if equal or out of order.
The value 0 marks an erased pile. No sorting, certificate data, eventual
period or partial mask is used in this check.
"""

from itertools import combinations, product


def check(limit=10080):
    assert limit >= 3456
    rows = {}
    for c in product(range(4), range(5), range(25)):
        steps = [v for v in c if v]
        deps = []
        for i, j in combinations(range(3), 2):
            if c[i] and c[j]:
                k = i if c[i] >= c[j] else j
                nxt = list(c)
                nxt[k] = abs(c[i] - c[j])
                deps.append(rows[tuple(nxt)])
        vals = bytearray(limit + 1)
        for x in range(limit+1):
            if any(dep[x] for dep in deps):
                continue
            if x > 0:
                if any(x >= v and vals[x-v] for v in steps):
                    continue
                win = False
                for i, v in enumerate(c):
                    if v > x:
                        nxt = list(c)
                        nxt[i] -= x
                        if rows[tuple(nxt)][x]:
                            win = True
                            break
                if win:
                    continue
            vals[x] = 1
        rows[c] = vals
    cores = list(product((0, 3), (0, 4), (0, 24)))
    assert all(rows[c][0] for c in cores[1:])
    passed = []
    for x in range(25, limit+1):
        short = all(rows[c][x] for c in cores[:-1])
        assert short == (x % 48 == 0), x
        if short and rows[cores[-1]][x]:
            passed.append(x)
    assert passed == list(range(48, 3361, 48))
    assert rows[cores[-1]][3405]
    assert all(rows[cores[-1]][x-24] for x in range(3456, limit+1, 48))
    print("Checked", limit-24, "larger fourth heaps and", len(passed), "full successes")


if __name__ == "__main__":
    check()
