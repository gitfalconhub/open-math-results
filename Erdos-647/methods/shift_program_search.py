"""Select divisor-check priorities on one interval, then verify two disjoint intervals.

Python 3.8+. Each interval is (base, base + WIDTH]. The schedules only order
possible certificates. The independent audit does direct modular divisions and
does not need the search, its bitsets, or the congruence-based training evaluator.
"""

from math import gcd
from random import Random


PERIOD = 360360
WIDTH = 10**10
MAX_DIVISOR = 2000
TRAIN = 10**30
TEST = 10**40
SHIFTS = tuple(range(1, 25))
SEED = 647
popcount = getattr(int, "bit_count", lambda number: bin(number).count("1"))


def wheel():
    factors = [d for d in range(1, PERIOD + 1) if PERIOD % d == 0]
    tau = {g: sum(g % d == 0 for d in factors) for g in factors}
    survivors = [r for r in range(PERIOD) if all(
        2 * tau[gcd(r - k, PERIOD)] <= k + 2 for k in SHIFTS
    )]
    if survivors != [0]:
        raise RuntimeError(f"Unexpected wheel survivors: {survivors}")


def wheel_multiples(base):
    return range(base // PERIOD + 1, (base + WIDTH) // PERIOD + 1)


def certificate_bitsets(base):
    ts = wheel_multiples(base)
    masks = {}
    for k in SHIFTS:
        counts = [0] * len(ts)
        for d in range(1, MAX_DIVISOR + 1):
            g = gcd(PERIOD, d)
            if k % g:
                continue
            step = d // g
            residue = (k // g) * pow(PERIOD // g, -1, step) % step
            for i in range((residue - ts.start) % step, len(ts), step):
                counts[i] += 1
        bits = bytearray((len(ts) + 7) // 8)
        for i, count in enumerate(counts):
            if 2 * count > k + 2:
                bits[i // 8] |= 1 << (i % 8)
        masks[k] = int.from_bytes(bits, "little")
    return masks, (1 << len(ts)) - 1


def evaluate(order, masks, pending):
    """Lexicographic objective: uncovered points, shift queries, prefix length."""
    queries = 0
    for i, k in enumerate(order):
        queries += popcount(pending)
        pending &= ~masks[k]
        if not pending:
            return 0, queries, i + 1
    return popcount(pending), queries, len(order)


def mutate(parent, rng):
    order = list(parent)
    a, b = rng.sample(range(len(order)), 2)
    if rng.randrange(2):
        order[a], order[b] = order[b], order[a]
    else:
        order.insert(a, order.pop(b))
    return tuple(order)


def train(masks, pending):
    rng = Random(SEED)
    pop = [SHIFTS] + [tuple(rng.sample(SHIFTS, len(SHIFTS))) for _ in range(39)]
    for _ in range(32):
        # Deduplicating the active prefix prevents identical-scoring tails
        # from taking over the population.
        ranked = sorted((evaluate(p, masks, pending), p) for p in set(pop))
        elites, prefixes = [], set()
        for score, p in ranked:
            prefix = p[:score[2]]
            if prefix not in prefixes:
                prefixes.add(prefix)
                elites.append(p)
            if len(elites) == 12:
                break
        pop = elites + [mutate(rng.choice(elites), rng) for _ in range(120)]
    return min(pop, key=lambda p: (evaluate(p, masks, pending), p))


def direct_audit(base, order):
    if base - max(SHIFTS) <= max(PERIOD, MAX_DIVISOR)**2:
        raise ValueError("Divisors and complements may overlap.")
    counts = [0] * len(order)
    missing = []
    for t in wheel_multiples(base):
        n = PERIOD * t
        for j, k in enumerate(order):
            m = n - k
            found = 0
            for d in range(1, MAX_DIVISOR + 1):
                if m % d == 0:
                    found += 1
                    if 2 * found > k + 2:
                        break
            if 2 * found > k + 2:
                counts[j] += 1
                break
        else:
            missing.append(n)
    return counts, missing


def main():
    wheel()
    train_masks, train_all = certificate_bitsets(TRAIN)
    order = train(train_masks, train_all)
    # Freeze the entire ordering before constructing any holdout masks.
    print(f"Frozen order {order}", flush=True)
    for base in (TRAIN, TEST):
        masks, pending = (train_masks, train_all) if base == TRAIN else certificate_bitsets(base)
        score = evaluate(order, masks, pending)
        baseline = evaluate(SHIFTS, masks, pending)
        counts, missing = direct_audit(base, order)
        size = len(wheel_multiples(base))
        direct_queries = sum((j + 1) * count for j, count in enumerate(counts))
        direct_queries += len(order) * len(missing)
        if score[:2] != (len(missing), direct_queries) or sum(counts) + len(missing) != size:
            raise RuntimeError("The direct and congruence-based independent audits disagree.")
        print(f"({base}, {base + WIDTH}]  wheel={WIDTH-size} remaining={size}")
        print(f"ascending (uncovered, queries, prefix)={baseline}, evolved={score}")
        print(f"newly certified per shift={list(zip(order[:score[2]], counts[:score[2]]))}")
        print(f"uncertified={missing}", flush=True)


if __name__ == "__main__":
    main()
