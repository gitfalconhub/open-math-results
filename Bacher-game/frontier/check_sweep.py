"""Independent check of the five-state lower-bound certificate.

Python 3. No Lean, SAT solver or third-party package is required.
This program checks the finite table and relaxation. The game and the
prime-power pattern counts are proved in the Lean files.
"""

from itertools import product


# Columns are (odd zero mark, even one mark) in binary order.
T = (
    ((0, 0), (1, 0), (2, 0), (3, 0)),
    ((0, 0), (1, 0), (2, 0), (1, 1)),
    ((2, 0), (3, 0), (2, 0), (3, 0)),
    ((2, 0), (3, 0), (2, 0), (4, 1)),
    ((4, 0), (4, 0), (2, 1), (3, 1)),
)
BIAS = (0, 2, 1, 5, 10)
# Columns are (fill, earlier bit) in binary order.
CREDIT = ((0, 0, 0, 0), (3, 0, 0, 0), (0, 1, 0, 1),
          (3, 1, 0, 1), (1, 0, 1, 0))


def arcs():
    """Try both possible earlier middle bits, counting the two edges."""
    result = [[] for _ in range(4)]
    for a, left, right, mid in product(range(4), range(4), range(4), range(2)):
        z, d = divmod(a, 2)
        f, x = divmod(left, 2)
        g, y = divmod(right, 2)
        if (z and (mid or (f and g))) or (d and not (g or y)):
            continue
        result[a].append((left, right, (x != mid) + (mid != y)))
    return result


def local(edges):
    assert max(BIAS) == 10 and not any(CREDIT[0])
    checks = 0
    for s, row in enumerate(T):
        assert sum(11*fee + BIAS[j] for j, fee in row) == 4*(2+BIAS[s])
        for a, (j, fee) in enumerate(row):
            for left, right, change in edges[a]:
                assert fee + CREDIT[j][right] <= CREDIT[s][left] + change
                checks += 1
    print("Admissible local comparisons", checks)


def paths(edges, depth):
    """Compare the scan with a direct shortest-path computation."""
    tested = 0
    each = [0]*(depth+1)

    def step(s, bill, costs, length):
        nonlocal tested
        tested += 1
        assert bill == min(costs)
        each[length] += bill
        if length == depth:
            return
        for a, (j, fee) in enumerate(T[s]):
            new = [2*depth+1]*4
            for left, right, change in edges[a]:
                new[right] = min(new[right], costs[left]+change)
            step(j, bill+fee, new, length+1)

    step(0, 0, [0]*4, 0)
    for m, value in enumerate(each):
        assert (2*m-10)*4**m <= 11*value <= 2*m*4**m
    print("Mark strings through", depth, "letters checked", tested)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without optimization so assertions run.")
    edges = arcs()
    local(edges)
    paths(edges, 8)
