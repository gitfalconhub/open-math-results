"""Independent checks of the last-drop test and the three run estimates.

Read fast_check.cpp output, or run --synthetic for a finite check of
the abstract count from marked sites, without using the game recurrence.
"""
import sys
from itertools import product


def variation(z):
    return sum(a != b for a, b in zip(z, z[1:]))


def direct(lines):
    F = {}
    tested = possible = survivors = boundary = 0
    other = total = maximum = tiny = 0
    last30 = last20 = last10 = None
    last = 11
    for line in lines:
        k, q, val, _, changed, _, _, mixed, spill, f, w = line.split()
        k, q = int(k), int(q)
        assert k == last + 1 and q == k // 3
        last = k
        assert len(f) == len(w) == k - 1 and set(f + w) <= set("01")
        assert variation(f) == int(val)
        assert sum(a != b for a, b in zip(f, w)) == int(changed)
        F[k] = f
        if k < 15:
            continue
        if k % 3 == 0:
            tested += 1
            A = F[k-1][q-1:2*q+1]  # A[0] through A[q+1]
            x = A.rfind("10") + 1
            good = x >= 2 and A[x-2:x+1] == "010"
            possible += good
            # fast_check omits site 0. Conservatively keep x=2.
            boundary += good and x == 2
            good = good and (x == 2 or F[k-2][x-3] == "1")
            survivors += good
            if not good:
                assert int(mixed) == 0 and f == w
            assert int(spill) == 0
            cost = 2 * int(good)
        elif k % 3 == 1:
            other += 1
            G = F[k-1][2*q-1:q-1+2*q]  # G[0] through G[q-1]
            A = F[k-2][q-1:2*q-1]
            T = F[k-3]
            assert len(A) == len(G) == q
            matches = sum(G[j-1:j+1] == "00" and A[j-2:j+1] == "010"
                          and T[j-3] == "1" for j in range(4, q))
            limit = 1 + min((q+1)//4, 1+matches, (variation(A[3:])+6)//4)
            assert limit <= 1 + (k+2)//12
            total += limit
            maximum = max(maximum, limit)
            tiny += limit <= 2
            cost = 2 * limit
        else:
            # Previous disjoint-triples bound in the remaining class.
            a = 2 + (k % 3)
            ell = k - 2*q - 2
            G = F[k-1][2*q-1:2*q+ell]
            cost = a + 2 * sum(G[j-2:j+1] == "001" for j in range(a+1, ell+1))
        price = variation(w) + cost
        assert variation(f) <= price
        if 10*price >= 3*(k-2):
            last30 = k
        if 10*price >= 2*(k-2):
            last20 = k
        if 10*price >= k-2:
            last10 = k
    assert last >= 16
    print("through", last, "multiples", tested, "last 010", possible,
          "survive", survivors, "boundary x=2", boundary)
    print("one above", other, "sum limits", total, "max", maximum, "at most two", tiny)
    print("last failures at 30%, 20%, 10%", last30, last20, last10)


def synthetic():
    # All interior intervals of lengths 1..13. Enumerate control
    # words and all nonempty lists of starts and selected marks,
    # without imposing the spacing bound to be tested.
    checked = repeated = tight = 0
    for n in range(1, 14):
        for bits in product("01", repeat=n):
            A = "".join(bits)
            marks = [j for j in range(2, n) if A[j-2:j+1] == "010"]
            limit = (variation(A)+6)//4
            def visit(prev, lastmark, count):
                nonlocal checked, repeated, tight
                assert 4*count <= n+4 and count <= limit
                checked += 1
                repeated += count >= 3
                tight += 4*count == n+4 and count >= 2
                for j in marks:
                    if j < prev+2 or j+1 >= n:
                        continue
                    if lastmark is not None:
                        if "1" not in A[lastmark+1:j-2]:
                            continue
                        assert lastmark+4 <= j
                    for r in range(j+1, n):
                        visit(r, j, count+1)
            for start in range(n):
                visit(start, None, 1)
    print("synthetic", checked, "three or more starts", repeated, "tight", tight)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require assertions")
    if sys.argv[1:] == ["--synthetic"]:
        synthetic()
    elif len(sys.argv) == 1:
        direct(sys.stdin)
    else:
        raise SystemExit("use --synthetic or read fast_check output from stdin")
