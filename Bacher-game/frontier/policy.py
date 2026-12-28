"""Small exhaustive check of the interval packing and endpoint tests.

Use Python 3 with no dependencies. Indices start at zero. For a mask of
length b+1, vary a and the nondecreasing left endpoints on [a,b]. This
includes nonempty input prefixes before the output window. '?' allows
either input bit independently. There is no game recurrence in this test.
"""

from itertools import combinations_with_replacement, product


def direct(mask, intervals):
    """List every completion with its one-run count and adjacent changes."""
    for bits in product(*("01" if c == "?" else c for c in mask)):
        word = "".join(bits)
        out = "".join("0" if "0" in word[l:r + 1] else "1" for l, r in intervals)
        runs = ("0" + out).count("01")
        changes = sum(u != v for u, v in zip(out, out[1:]))
        yield word, runs, changes


def pack(mask, intervals, cuts):
    """Scan once, tracking the latest forced zero and latest possible gap."""
    stop = hole = last = -1
    passed = processed = count = 0
    for l, r in intervals:
        while processed <= r:
            if mask[processed] == "0" or processed in cuts:
                stop = processed
            processed += 1
        while passed < l:
            if mask[passed] != "1":
                hole = passed
            passed += 1
        if stop < l and (last == -1 or last < hole):
            last = r
            count += 1
    return count


def check(mask, intervals):
    exact = list(direct(mask, intervals))
    optimum = max(delta for _, _, delta in exact)
    choices = []
    for (l, r), edge in ((intervals[0], 0), (intervals[-1], -1)):
        holes = [i for i in range(l, r + 1) if mask[i] != "1"]
        choices.append([None, holes[edge]] if holes else [None])
    scores = {}
    for left, right in product(*choices):
        # A coincident pair of cuts forces only one input bit to zero.
        cuts = {left, right} - {None}
        target = max(runs for z, runs, _ in exact if all(z[i] == "0" for i in cuts))
        greedy = pack(mask, intervals, cuts)
        if target != greedy:
            raise AssertionError((mask, intervals, cuts, target, greedy))
        scores[left is not None, right is not None] = (
            2 * greedy - (left is None) - (right is None)
        )
    if max(scores.values()) != optimum:
        raise AssertionError((mask, intervals, scores, optimum))
    return len(exact), scores


def main():
    cases = completions = packings = 0
    witnesses = {}
    for b in range(5):
        for a in range(b + 1):
            for starts in combinations_with_replacement(range(b + 1), b - a + 1):
                intervals = tuple(zip(starts, range(a, b + 1)))
                if any(l > r for l, r in intervals):
                    continue
                for chars in product("01?", repeat=b + 1):
                    mask = "".join(chars)
                    size, scores = check(mask, intervals)
                    cases += 1
                    completions += size
                    packings += len(scores)
                    # Even for the identity map with both endpoints unknown,
                    # each of the four tests can be the sole maximizer.
                    if a or starts != tuple(range(b + 1)) or mask[0] != mask[-1] or mask[0] != "?":
                        continue
                    best = max(scores, key=scores.get)
                    if list(scores.values()).count(scores[best]) == 1:
                        witnesses.setdefault(best, (mask, tuple(scores.values())))
    if len(witnesses) != 4:
        raise AssertionError(witnesses)
    print(cases, "windows with masks,", completions, "completions,", packings, "packings")
    print("Unique winners for the identity map. Each True means cut that endpoint.")
    print("pay both, cut right, cut left, cut both")
    for pair, witness in sorted(witnesses.items()):
        print(pair, witness)


if __name__ == "__main__":
    main()
