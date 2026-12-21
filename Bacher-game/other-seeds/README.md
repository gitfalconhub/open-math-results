# Six-pile sets and their possible seventh entries

In Roland Bacher's game, a player subtracts the smaller of two piles from the larger. For equal piles, one copy is removed. A singleton is a loss for the player to move. Call a set **hereditary** if the player to move loses on every nonempty subset. Bacher asks whether such a set can be infinite. These calculations settle several finite ranges. [Bacher's original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

## All six-element sets through 120

Exactly four six-element subsets of `{1,…,120}` are hereditary. Three are the first six powers of two multiplied by 1, 2 or 3. The fourth is **{1,2,4,8,32,80}**.

The verifier constructs every increasing six-set that passes all its two- and three-element tests. There are 30 candidates. Dividing by a common factor preserves every move and leaves 28 distinct candidates. The verifier checks every nonempty subset of each of the two primitive hereditary sets. For each of the other 26 candidates, the certificate lists a subset and the verifier establishes a first-player win on that subset. [Six-set certificate](small-six-certificates.txt)

## Adding a seventh entry to {1,2,4,8,32,80}

For every positive integer $x\le1{,}048{,}576$ outside this six-set, some subset of its union with $x$ is a first-player win. A witness of size at most **five** always suffices. The scan includes added numbers smaller than 80.

| Largest subset size checked | Added values passing every test |
|---:|---:|
| 2 | 16,384 |
| 3 | 9,831 |
| 4 | 2,956 |
| 5 | 0 |

A longer search found the first addition for which all 119 nonempty subsets of size five or less are losing. It is **2,239,232**. A six-pile subset wins, so every addition through 2,239,232 fails. The computation also restricts every addition passing the five-pile tests to 84 residue classes modulo 40,320. [Exact obstruction and certified residue classes](first-six-pile-obstruction/README.md)

## Two additions to {1,2,4,8,16}

Among the positive integers through 4,096 outside these five powers of two, exactly **72** individually extend them to a hereditary six-set. No pair of distinct additions in that range extends them to a hereditary seven-set.

It suffices to examine the 2,556 unordered pairs drawn from the 72 individually eligible integers. For the 71 pairs containing 32, the verifier runs the game recurrence on all 63 nonempty cores of the six powers of two. The file supplies a winning subset for each of the other 2,485 pairs. Its left-hand columns are the added numbers, and the entries following the separator give the actual winning subset. There are 1,231 two-element, 1,157 four-element, 96 five-element and one six-element witness in this selection. For example, adding 128 and 3,104 fails on **{1,2,4,8,128,3104}**. [Two-addition certificates](two-extra-witnesses.txt)

The tests also cover all larger partners through 65,536 for the following seven individual additions to the same five powers of two. Every resulting six-set is hereditary. The value in the last column is the smallest size bound that exhausts its possible extensions in this range.

| Sixth entry | Seventh entries through 65,536 that pass all tests of sizes 2, 3, 4, 5, 6, stopping at zero | Sufficient witness size |
|---:|---|---:|
| 128 | 1,024 · 1,024 · 147 · 1 · 0 | 6 |
| 160 | 1,023 · 1,023 · 2 · 0 | 5 |
| 192 | 1,024 · 1,024 · 3 · 0 | 5 |
| 224 | 1,022 · 1,022 · 0 | 4 |
| 256 | 1,024 · 1,024 · 120 · 1 · 0 | 6 |
| 288 | 1,023 · 1,023 · 1 · 0 | 5 |
| 320 | 1,026 · 1,026 · 121 · 4 · 0 | 6 |

For the 80 seed and these seven branches, extensions beyond their respective endpoints remain unclassified here. The separate maximality proof for the original six powers of two applies to every positive added integer. [Original six powers and independent certificate](../six-set/README.md)

## How to replay

From this directory, run Python 3.9 or newer with a C++17 compiler available as `c++`. The extended run checks every result above. The default run checks the 120 census, the 4,096 square, and the million-value scan.

```sh
python3 verify.py --longer
```

The full local replay exited successfully in 51.72 seconds, including compilation. The system reported 124.1 MiB maximum resident memory for a child process. The verifier runs the calculations sequentially and stores its compiled programs in a temporary directory.

The direct game checker retains a fixed label for each pile, stores deleted piles as zero, and visits the full Cartesian box in mixed-radix index order. A move decreases one coordinate. Every child therefore has a lower index, and a state wins exactly when some child loses. Swapping two equal piles only exchanges their labels, so either equal-pile deletion gives the same outcome. The search that found the witnesses used sorted tuples and moved the reduced pile to its new place. The labeled checker verifies them using a separate representation. [Direct checker](box.hpp) · [Python replay](verify.py)

For the long scans, fix a multiset $C$ and write $P_C(x)$ for the indicator that $C$ with the additional pile $x$ loses. When $x>\max C$, a move either changes two piles inside $C$, or subtracts one $a\in C$ from $x$. Thus $P_C(x)=1$ exactly when every resulting smaller-core row at $x$ is zero and every $P_C(x-a)$ is zero. The direct labeled checker supplies the initial values. The replay computes rows in 64-bit blocks, preserving enough old blocks for the largest subtraction. It checks the same recurrence as a bitwise identity at each new block. The original search used 128-bit blocks and a separately implemented sorted base table. Every finite-range outcome follows by induction on the core sum and then on the added pile. [Row checker](rows.cpp)

Bacher supplied the first six powers of two as a hereditary example and gave a winning five-pile counterexample to extending that pattern indefinitely. Toolbloxindex previously proved eventual periodicity for a fixed seed and maximality of the three-element set {1,6,8} in Bacher’s game. David Collins examined restrictions on the usual two-pile Euclid game, which ends when the entries become equal. [Bacher](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm) · [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) · [Collins, *Variations on a Theme of Euclid*](https://ftp.gwdg.de/pub/misc/EMIS/journals/INTEGERS/papers/fg3/fg3.pdf)
