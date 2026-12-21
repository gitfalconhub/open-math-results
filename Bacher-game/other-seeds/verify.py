"""Replay the small six-set census and bounded extensions of other Bacher-game seeds."""
import argparse
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIVE = (1, 2, 4, 8, 16)


def normalized(state):
    scale = gcd(*state)
    return tuple(x // scale for x in state)


@lru_cache(None)
def tiny_win(state):
    """Independent sorted game recursion, used only for pairs and triples up to 120."""
    for i, smaller in enumerate(state):
        for j in range(i + 1, len(state)):
            child = list(state)
            difference = child.pop(j) - smaller
            if difference:
                child.append(difference)
            if not tiny_win(tuple(sorted(child))):
                return True
    return False


def enumerate_low_seeds():
    level = [()]
    for size in range(1, 7):
        next_level = []
        for seed in level:
            for x in range(seed[-1] + 1 if seed else 1, 121):
                if any(tiny_win((a, x)) for a in seed):
                    continue
                if any(tiny_win((a, b, x)) for a, b in combinations(seed, 2)):
                    continue
                next_level.append((*seed, x))
        level = next_level
    return level


def check_box(binary, positions, expected):
    """The box is filled once for all positions of the same length in this batch."""
    bounds = tuple(map(max, zip(*positions)))
    data = ''.join(' '.join(map(str, state)) + '\n' for state in positions)
    result = subprocess.run([binary, *map(str, bounds)], input=data, check=True,
                            text=True, capture_output=True)
    assert result.stdout.splitlines() == [expected] * len(positions), bounds


def read_certificates(filename):
    certificates = {}
    for line in (HERE / filename).read_text().splitlines():
        key_text, value_text = line.split(':')
        key = tuple(map(int, key_text.split()))
        assert key not in certificates
        certificates[key] = None if value_text.strip() == 'P' else tuple(map(int, value_text.split()))
    return certificates


def check_small_six(box):
    candidates = enumerate_low_seeds()
    assert len(candidates) == 30
    certificates = read_certificates('small-six-certificates.txt')
    assert set(certificates) == {normalized(s) for s in candidates}
    assert len(certificates) == 28
    winners_checked = set()
    good = []
    for seed, witness in certificates.items():
        if witness is None:
            good.append(seed)
            subsets = [s for k in range(1, 7) for s in combinations(seed, k)]
            check_box(box, [(0,) * (6 - len(s)) + s for s in subsets], 'P')
        else:
            assert len(set(witness)) == len(witness) and set(witness) <= set(seed)
            witness = normalized(witness)
            if witness not in winners_checked:
                check_box(box, [witness], 'N')
                winners_checked.add(witness)
    assert set(good) == {(*FIVE, 32), (1, 2, 4, 8, 32, 80)}
    all_good = [s for s in candidates if normalized(s) in good]
    assert len(all_good) == 4
    print('Below or equal to 120: four hereditary six-sets, two after dividing by the gcd.', flush=True)
    tiny_win.cache_clear()


def row_scan(binary, seed, limit, max_core):
    result = subprocess.run([binary, str(limit), str(max_core), *map(str, seed)],
                            capture_output=True, check=True, text=True)
    survivors = [int(line) for line in result.stdout.splitlines()]
    counts = dict(tuple(map(int, line.split())) for line in result.stderr.splitlines())
    assert len(set(survivors)) == len(survivors) == counts[max_core + 1]
    return survivors, counts


def pair_wins(a, b):
    # Euclidean division counts consecutive forced subtractions. The last
    # quotient includes the move deleting one of the final equal piles.
    moves = 0
    while a:
        quotient, remainder = divmod(b, a)
        moves += quotient
        b, a = a, remainder
    return moves % 2 == 1


def check_two_extras(box, rows):
    additions, _ = row_scan(rows, FIVE, 4096, 5)
    assert len(additions) == 72 and min(additions) == 32
    # Check also pairs containing the original sixth pile, 32, within this exact range.
    original_survivors, _ = row_scan(rows, (*FIVE, 32), 4096, 6)
    assert not original_survivors
    candidates = {(x, y) for x, y in combinations(additions, 2) if x != 32}
    certificates = read_certificates('two-extra-witnesses.txt')
    assert set(certificates) == candidates and len(candidates) == 2485
    groups = {}
    counts = {}
    for (x, y), witness in certificates.items():
        assert (witness is not None and witness == tuple(sorted(set(witness)))
                and witness[-2:] == (x, y) and set(witness[:-2]) <= set(FIVE))
        counts[len(witness)] = counts.get(len(witness), 0) + 1
        if len(witness) == 2:
            assert pair_wins(x, y)
        else:
            state = normalized(witness)
            groups.setdefault(state[:-2], set()).add(state)
    assert counts == {2: 1231, 4: 1157, 5: 96, 6: 1}
    for states in groups.values():
        check_box(box, sorted(states), 'N')
    print('Two extras through 4096: all 2556 pairs of individually admissible additions fail.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--longer', action='store_true',
                        help='add all seven specified fixed-seed branches through 65536')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        row_binary = Path(temporary) / 'rows'
        box_binary = Path(temporary) / 'box'
        for target, source in [(row_binary, 'rows.cpp'), (box_binary, 'box_main.cpp')]:
            subprocess.run(['c++', '-O3', '-std=c++17', HERE / source, '-o', target], check=True)
        check_small_six(box_binary)
        check_two_extras(box_binary, row_binary)
        survivors, counts = row_scan(row_binary, (1, 2, 4, 8, 32, 80), 1_048_576, 4)
        assert not survivors and counts == {2: 16_384, 3: 9_831, 4: 2_956, 5: 0}
        print('The 80 seed has no extension through 1048576. A subset of size at most five always wins.', flush=True)
        if args.longer:
            expected_counts = {
                128: (1024, 1024, 147, 1, 0),
                160: (1023, 1023, 2, 0),
                192: (1024, 1024, 3, 0),
                224: (1022, 1022, 0),
                256: (1024, 1024, 120, 1, 0),
                288: (1023, 1023, 1, 0),
                320: (1026, 1026, 121, 4, 0),
            }
            for extra, expected in expected_counts.items():
                survivors, counts = row_scan(row_binary, (*FIVE, extra), 65_536, len(expected))
                assert not survivors and counts == dict(enumerate(expected, 2))
                print(f'The {extra} seed has no extension through 65536.', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization so the proof checks remain active.')
    main()
