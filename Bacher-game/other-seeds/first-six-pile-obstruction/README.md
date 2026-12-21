# Smallest addition that requires a six-pile obstruction for the 80 seed

Let S = {1,2,4,8,32,80}. In Roland Bacher's game, the player subtracts the smaller of two piles from the larger, discarding zero. A player with one pile loses. A P-position loses for the player to move, and an N-position wins. [Original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

**The least positive integer x outside S for which every subset of S ∪ {x} of size at most five is P is 2,239,232.** At this x all 119 nonempty subsets through size five are P. The six-pile subset {1,2,4,8,32,2,239,232} is N. Its unique winning move subtracts 32 from the largest pile, leaving {1,2,4,8,32,2,239,200}. Thus x supplies a counterexample to the proposed five-pile obstruction for every addition, and a six-pile obstruction rules out this particular addition as a hereditary extension.

## Exact interval

The independent 64-bit replay checked all positive additions through 2,239,232, excluding the six entries already present. The counts show how many additions still pass every test up to each cardinality. It also checks all nonempty subsets of the seed itself and enforces the game recurrence as a bit identity on every computed block. [Row checker](../rows.cpp)

| Maximum tested size | Passing additions |
|---:|---:|
| 2 | 34,987 |
| 3 | 20,993 |
| 4 | 6,344 |
| 5 | 1 |

Two implementations used different base-state representations and word widths. The discovery search used a sorted boundary table and a 128-bit recurrence on 19,327 reachable core multisets. The independent replay uses labeled piles and 64-bit words. For each fixed core and x greater than the largest core entry, a legal move either changes two core piles or subtracts one core entry from x. Starting from direct finite base values, inducting first on the sum of the core and then on x therefore fixes every output. For the six-pile counterexample, the direct move test lists every P follower by applying the sorted 128-bit version to each option. [Discovery search](first.cpp) · [Winning-move check](winning-move.cpp)

## Restriction for every positive addition

Every x passing the five-pile tests belongs to one of **84 residues modulo 40,320**, all congruent to 192 modulo 320. The least example is 21,632 modulo 40,320. Whether any other residue actually contains a five-pile survivor remains open in this calculation. Additions below 65,536 were checked exactly. From 65,536 onward the certificate assigns lower and upper P bounds for each row and each residue, checks their compatibility with the recurrence at the start and across the wrap, and intersects the upper P bounds of all the required rows. Exactly 84 residues remain possible. The checker enumerates the transitions and validates the initial states independently. The largest live interval array allocation reported by the producer was 15,227,424 bytes. [Residue list](check40320.res) · [Certificate builder](cert.cpp) · [Checker](s80-audit.hpp)

## Replay

From this directory use Python 3 and a C++17 compiler with 128-bit integer support.

```sh
python3 replay.py
```

The replay compiles the three programs and runs them sequentially. It checks the exact interval, the explicit six-pile winning move, and the periodic necessary restriction. The first independent finite replay took 20.62 seconds. This example and the finite interval leave the existence of a hereditary extension beyond 2,239,232 unresolved.

The end-to-end replay, including compilation, passed in 29.60 seconds on the local machine.
