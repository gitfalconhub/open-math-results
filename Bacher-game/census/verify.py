"""Replay the hereditary seven-set census on {1,...,600} with a C++17 compiler."""

import subprocess
import tempfile
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_values(text):
    return [tuple(map(int, line.split())) for line in text.splitlines() if line]


def normalized(state):
    scale = gcd(*state)
    return tuple(a // scale for a in state)


@lru_cache(None)
def direct_wins(state):
    for j in range(1, len(state)):
        for i in range(j):
            child = list(state)
            value = child.pop(j) - state[i]
            if value:
                child.append(value)
            if not direct_wins(tuple(sorted(child))):
                return True
    return False


def enumerate_candidates(binary, limit):
    run = subprocess.run([binary, str(limit)], check=True, text=True,
                         capture_output=True)
    return read_values(run.stdout), read_values(run.stderr)


def main():
    with tempfile.TemporaryDirectory() as temp:
        binaries = {}
        for name in ('triples', 'box'):
            target = Path(temp) / name
            subprocess.run(['c++', '-std=c++17', '-O3', HERE/(name+'.cpp'),
                            '-o', target], check=True)
            binaries[name] = target

        small_limit = 32
        actual, small_counts = enumerate_candidates(binaries['triples'], small_limit)
        levels = [[] for _ in range(8)]
        levels[0].append(())
        for size in range(1, 8):
            for seed in levels[size-1]:
                for v in range(seed[-1]+1 if seed else 1, small_limit+1):
                    if any(direct_wins((u,v)) for u in seed):
                        continue
                    if any(direct_wins((a,b,v)) for a,b in combinations(seed,2)):
                        continue
                    levels[size].append((*seed,v))
        assert actual == levels[7]
        assert small_counts == [(k,len(levels[k])) for k in range(1,8)]

        candidates, counts = enumerate_candidates(binaries['triples'], 600)
        assert counts == list(enumerate(
            [600,89750,1439935,1155699,121637,12068,1262], 1))
        assert len(set(candidates)) == len(candidates) == 1262
        winners = set(read_values((HERE/'winning-subsets.txt').read_text()))
        assert len(winners) == 298
        for state in sorted(winners):
            assert len(state) in (4,5) and tuple(sorted(set(state))) == state
            assert min(state)>0 and gcd(*state) == 1
            result = subprocess.check_output([binaries['box'],*map(str,state)],
                                             text=True)
            assert result.strip() == 'N', state

        for seed in candidates:
            assert any(normalized(subset) in winners
                       for size in (4,5) for subset in combinations(seed,size)), seed
        print('All 1,262 seven-sets surviving pairs and triples have a winning subset.')
        print('All 298 distinct normalized witnesses were checked directly.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without Python's optimization flag.")
    main()
