"""Recheck this Erdős #647 interval with GCDs and congruence sieves. Python 3.8+."""
from math import gcd

START = 10**22 + 10**18
STOP = START + 10**10
PERIOD = 360360
MAX_SHIFT = 64
SMALL_DIVISOR_LIMIT = 2000


def main():
    # If g | m and g² < m, all divisors e of g and their complements m/e are distinct.
    assert START - MAX_SHIFT > max(PERIOD, SMALL_DIVISOR_LIMIT)**2
    divisors = [d for d in range(1, PERIOD + 1) if PERIOD % d == 0]
    tau = {d: sum(d % e == 0 for e in divisors) for d in divisors}
    residues = [r for r in range(PERIOD)
                if all(2 * tau[gcd(r-k, PERIOD)] <= k+2 for k in range(1, MAX_SHIFT+1))]
    if residues != [0]:
        raise ValueError(f"Other residue classes survive: {residues}")
    first, last = START // PERIOD + 1, STOP // PERIOD
    size = last - first + 1
    undecided = set(range(size))
    for k in range(1, MAX_SHIFT+1):
        counts = [0] * size
        for d in range(1, SMALL_DIVISOR_LIMIT+1):
            # Exactly these t give d | PERIOD*t - k.
            common = gcd(PERIOD, d)
            if k % common:
                continue
            step = d // common
            target = ((k // common) * pow(PERIOD // common, -1, step)) % step if step > 1 else 0
            for i in range((target-first) % step, size, step):
                counts[i] += 1
        # These counted divisors and their distinct complements give an exact lower bound.
        undecided = {i for i in undecided if 2*counts[i] <= k+2}
        if not undecided:
            break
    if undecided:
        raise ValueError(f"{len(undecided)} unresolved: {sorted(undecided)[:20]}")
    print(f"Interval ({START}, {STOP}]")
    print(f"Eliminated by residue: {STOP-START-size}; individually: {size}; unresolved: 0")
    print(f"Final shift used: {k}; accepted small divisors at most {SMALL_DIVISOR_LIMIT}")


if __name__ == "__main__":
    main()
