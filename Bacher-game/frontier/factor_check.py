"""Regression checks for LiftIndex, LiftSeeds and RayFull. Python 3.9+."""
from math import lcm
from lookup16 import load_table
from pair_census import play
from ray_crosscheck import check
from cycles16 import additions


def main():
    nonempty = 0
    for seed, row in load_table().items():
        if seed and row["residues"]:
            nonempty += 1
            d = lcm(*(2*a for a in seed))
            assert (3*row["period"]) % d == 0
            if all(a % 3 for a in seed):
                assert row["period"] % d == 0
    checked = 0
    for a in range(1, 181):
        values = [play(a,r) for r in range(1,2*a+1)]
        for step in range(1,2*a+1):
            if 2*a % step:
                continue
            for r in range(step):
                orbit = values[r::step]
                checked += 1
                if all(orbit) or not any(orbit):
                    assert (3*step) % (2*a) == 0
    assert all(play(24, x) for x in (1,17,33))
    rays = 0
    for a in range(2,51,2):
        for b in range(a+1,106):
            if b % a not in (1, a-1) or not play(a,b):
                continue
            if check(a,b) == "finite":
                continue
            rays += 1
            p = additions((a,b))["period"]
            assert p == 2*a*b or (a % 3 == 0 and 3*p == 2*a*b)
    print("Unbounded nonempty starts", nonempty)
    print("Pair residue classes", checked)
    print("Unbounded two-pile tests", rays)
    assert (nonempty, checked, rays) == (106,66994,136)


if __name__ == "__main__":
    main()
