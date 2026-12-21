# Exactly when all 126 proper subsets hide a seven-pile win

**Bacher’s subtraction game · gitfalconhub · 17 December 2026**

Let S = {1, 2, 4, 8, 16, 32}. For any positive integer x outside S, play on S together with x. A move subtracts a smaller pile from a larger one, or deletes one of two equal piles. The player faced with one pile loses. Call a position P if the player about to move loses under optimal play.

## The result

For every such x, at least one nonempty subset gives the first player a win. **Every nonempty proper subset is P if and only if** x is 247,808 or
```
x = r + 2,882,880 t       (t = 0, 1, 2, ...)
r in {1,382,656, 1,469,056, 1,490,176, 1,772,416, 1,954,688, 2,080,640}.
```

For each of these values, all 126 nonempty proper subsets are losing for the player to move. They include every six-pile test. The full position reverses the outcome. For all other x outside S some smaller test already detects a first-player win. The earlier count of 37 examples through 2^24 is one exceptional value plus six terms of each of the six progressions.

The least eventual period is exactly 2,882,880. The six residues lie between 1,382,656 and 2,080,640. A shift preserving the set of residues must send the least and greatest residues back inside this interval. Its length is less than half the modulus, so only a zero shift modulo the modulus does both. The formula without the exceptional value applies for every x above 247,808. The asymptotic fraction is 6/2,882,880 = 1/480,480.

[Roland Bacher’s original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm) asks whether an infinite set has the losing property on *all* its nonempty finite subsets. These examples rule out relying on subsets of at most six elements as a universal test for finite sets. They do not decide the infinite question or give a seven-element set with Bacher’s property.

## Proof by checked finite bounds

For a nonempty multiset C of fixed smaller piles put F(C,x) = 1 when adding x to C gives P. Let children(C) consist of all positions reachable by one operation within C. For x > 32 all changes involving x must subtract a pile from x, so
```
F(C,x) = 1  iff  all F(D,x) = 0 for D in children(C)
                 and all F(C,x-a) = 0 for a in C.
```
The children have smaller sum. A core can contain repeated values. The code retains multiplicities for internal moves and removes duplicate subtraction distances only after computing the full set of internal followers. Positions with x at most 32 use the exact game recurrence on sorted multisets. All 63 nonempty subsets of the seed are checked separately. Singletons are P.

The verifier takes all cores obtained from the 63 subsets by internal moves. It checks 22,338 core rows. It computes the recurrence exactly through x = 4,194,303. With T = 4,194,304 and Q = 2,882,880 it then bounds every F(C,x) for x ≥ T by two Q-periodic bits. A lower bit 1 proves P. An upper bit 0 proves a win. A lower 0 and upper 1 leave a question undecided.

[The producer](verify.cpp) constructs the bounds in increasing dependency order. [The checker](audit.hpp) independently generates legal transitions and verifies the base decisions, exact blocks, child bounds, and that each output interval contains every allowed result of the recurrence. A value is forced P if all replies are forced wins. It is possibly P only if no reply is forced P. The initial edge starts with the last exact 64 bits before T. The periodic edges include the wrap from the last to the first block. Where the row and the aggregate child input have different compressed word periods, all pairs of phases are checked over their least common multiple. All distances are at most 32, so the preceding block and earlier bits in the current block suffice. Induction on core sum, then x, proves the bounds for all x. This is a certificate of containment, even if the complete game sequence has a different period.

Intersecting all 63 upper bounds rules out an extension at every residue, including the full seven-pile test. The exact prefix also gives none. Omitting the full test leaves seven exact successes before T. In the periodic part, five residues are forced, four are undecided, and all others are excluded.

## Resolving the four undecided cases

Remove pile 1. All four candidate residues are even, so dividing the remaining piles by two gives {1, 2, 4, 8, 16, x/2}. Scaling is a game isomorphism because subtraction and equality commute with multiplication by a positive integer. This tests the row with all five even seed piles and all its subtests. The other proper tests are still needed.

For the five-pile prefix {1, 2, 4, 8, 16} the program independently recovers 113 classes modulo 6,720 after 608. Each of the four candidates has two possible half-residues, since Q/2 is 3,360 modulo 6,720.

| x modulo Q | x/2 modulo 6,720 | Result of the scaled tests |
|---:|---:|---|
| 329,024 | 3,232 or 6,592 | Fail for both |
| 1,437,824 | 6,592 or 3,232 | Fail for both |
| 1,888,064 | 3,232 or 6,592 | Fail for both |
| 1,954,688 | 2,944 or 6,304 | Pass for both |

For the surviving residue every proper test except possibly the one omitting 1 was already forced P. The scaled result supplies the missing test. The program checks both lifts directly, including any half-arguments below T, so it does not extrapolate from the earlier five-pile result. This raises five forced progressions to six and excludes the other three possibilities. Comparing with the exact interval yields the single exception in the theorem.

## Reproducing the result

With a C++17 compiler, in this directory run

```sh
clang++ -O3 -std=c++17 -Wall -Wextra -DVALIDATE verify.cpp -o verify
./verify
```

The run requires roughly 2 GiB of available memory. The source refuses to compile with assertions disabled. It checks all inputs to the final classification before printing PASS. See [the recorded run](verification.txt).

[A short independent Python check](check_halves.py) verifies the smaller game with one integer per bit vector. It uses T = 1,024 and Q = 6,720, constructs 1,036 cores and solves for whole intervals by repeated substitution. A fixed point on a finite interval with a given incoming boundary is unique by induction on the bit index. It widens the incoming boundary to cover the end of the period, checking that the next period stays inside the same bounds. Run `python3 check_halves.py` with Python 3.9 or later. [Recorded output](halves.txt) confirms all four decisions. For the five-pile seed the independent checker finds ten exceptions to the eventual rule. The main program reports nine because it excludes x = 32, which already belongs to the six-pile seed. Both calculations agree on every shared input.

[Scaling.lean](Scaling.lean) proves that multiplication by any positive integer carries the legal moves exactly onto the legal moves from the scaled position. It then proves that membership in any set satisfying the losing-position rule is preserved in both directions. The multiset conventions follow Sudharsan Rajendiran’s [Left to Solve statement](https://lefttosolve.com/p/mo-401753).

[Arithmetic.lean](Arithmetic.lean) isolates the two-lift arithmetic and the consequences of the residue formula. The formal result about resolving an ambiguous class assumes the indicated smaller tests. Both Lean files compile with Lean 4.33.1 at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with the following commands in an environment with that dependency.

```sh
lake env lean -j1 -DwarningAsError=true Scaling.lean
lake env lean -j1 -DwarningAsError=true Arithmetic.lean
```

[The axiom audit](lean-axioms.txt) lists only standard Lean axioms. The game recurrence and the large interval computation are checked by C++. The game theorem is computer-assisted and has no end-to-end Lean certificate.

## Credits

Bacher posed the game. The fixed-core periodicity method is prior work, including [Toolbloxindex’s certificate and code](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and the [MathOverflow partial answer and linked calculations](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm) reporting the 113-class five-pile result. The present calculation reuses the gitfalconhub project’s earlier six-pile verifier. It classifies the extensions that pass every proper-subset test and uses scaling to resolve ambiguous intervals. The gitfalconhub project used OpenAI Codex to derive the argument, write the code and check the results. No priority or platform award is claimed.
