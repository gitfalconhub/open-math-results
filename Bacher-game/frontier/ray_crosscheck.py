"""Independent recurrence check of the short window and period tests.

Python 3.9+, no third-party packages. The general proofs are in RayBridge.
"""
from collections import Counter
from math import lcm
from cycles16 import stream, bit, additions
from pair_census import play, eligible


def least_period(mask):
    word = bytes(mask)
    return (word + word).find(word, 1)


def check(a, b):
    triple = stream((a, b))
    threshold = b*(3*a+b)
    assert threshold >= triple[0] and (2*a) % triple[1] == 0
    short = [bit(triple, x) and play(a, x)
             for x in range(threshold, threshold+2*a)]
    keep = {(threshold+i) % (2*a) for i, yes in enumerate(short) if yes}
    # This second calculation uses every sublist's game recurrence and
    # finds a period by comparing entire states.
    full = additions((a, b))
    p = full["period"]
    r = full["residues"]
    assert bool(r) == bool(keep)
    if not r:
        assert p == 1
        return "finite"
    assert p == lcm(2*b, least_period(short))
    wide = lcm(p, 2*a, 2*b)
    residues = set(r)
    repeated = {x for x in range(wide) if x % p in residues}
    valid = any(eligible(a,x) and eligible(b,x) for x in repeated)
    assert valid == any(eligible(a,x) for x in keep)
    if a & (a-1) == 0:
        assert p == 2*a*b
    if not valid:
        assert keep == {a//2}
        assert p == 2*a*b
        assert repeated == {x for x in range(a//2, wide, 2*a) if play(b,x)}
        return "blocked"
    return "passes"


def main():
    stats = Counter()
    examples = []
    for a in range(2,51,2):
        for b in range(a+1,106):
            if b % a not in (1, a-1) or not play(a,b):
                continue
            result = check(a,b)
            stats[result] += 1
            if result != "passes":
                examples.append((a,b,result))
    print("Good pairs checked", sum(stats.values()), dict(stats))
    print("Exceptions", examples)


if __name__ == "__main__":
    main()
