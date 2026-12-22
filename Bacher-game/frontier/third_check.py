"""Check the possible loss of a factor of three for good pairs through 82.

Python 3.9+. This auxiliary calculation is separate from the Lean proofs.
"""
from math import gcd, lcm
from pair_census import play, stream, bit


def witness(a, b, step):
    # Work on multiples of the gcd. Scale invariance preserves all tests.
    g = gcd(a,b)
    u, v = a//g, b//g
    base = step//g
    first, p, _ = row = stream((u,v))
    overlap = gcd(p, base)
    reachable = {n % overlap for n in range(first, first+p) if bit(row,n)}
    for r in range(1, base+1):
        if r % overlap not in reachable:
            continue
        x = g*r
        if not (play(a,x) and play(b,x)):
            continue
        # CRT gives arbitrarily large hits with the same residues.
        # A genuine period equal to one or two thirds modulo step
        # would require both rotated positions to pass both pairs.
        for t in (1,2):
            y = x+t*(step//3)
            if not (play(a,y) and play(b,y)):
                return r, t
    raise AssertionError((a,b))


def main():
    good = 0
    needs_test = 0
    for b in range(2,83):
        for a in range(1,b):
            if not play(a,b):
                continue
            good += 1
            step = lcm(2*a,2*b)
            if step % 3 == 0:
                needs_test += 1
                witness(a,b,step)
    print("Good pairs",good,"checked by a rotating residue",needs_test)
    assert (good,needs_test) == (1685,934)
    assert all(play(15,x) for x in (6,16,26))


if __name__ == "__main__":
    main()
