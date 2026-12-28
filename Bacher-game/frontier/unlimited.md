# An unlimited last multiplier in Bacher’s game

In [Roland Bacher’s subtraction game](https://mathoverflow.net/questions/401753), a move chooses two positive piles and subtracts the smaller from the larger. A tie deletes one copy. A **P** position loses for the player to move. An **N** position has a move to a P position. A set is **good** when every nonempty finite subset is P.

## Result

Choose $x$ among **the multiples of six from 12 through 144**. For **every** pair of positive integers $c,d$ the four-element set

$$
\{d,dx,4dx,8cdx\}
$$

is good. For example, $\{1,18,72,144c\}$ works for every $c\ge1$. The choices are individual. Combining two choices for the last number introduces new tests. The [infinite-set question](https://lefttosolve.com/p/mo-401753) remains open.

[SeedExamples](SeedExamples.lean) proves this with one compiler-backed check of the small inputs. The step from the small tests at a scale to **all** positive $c,d$ uses only the standard Lean axioms. The argument has no upper bound on the size of the last pile.

The [previous polynomial theorem](even-chains.md) allows all sufficiently large even $x$ at any fixed exponent and requires $c\le x^e$. Neither result implies the other.

[FiveTransfer](FiveTransfer.lean) also proves that for the listed scales and all positive $c,d$, every one of the 30 nonempty proper subsets of $\{d,dx,2dx,4dx,8cdx\}$ is P. More generally, at any positive even scale $x$, a successful ratio-four set at multiplier $j$ implies the proper-subset conclusion for every positive $c\le j$. This follows by [checking the five deletions](five-pile-test.md). The outcome of the five-pile position itself is a separate test.

## The small tests

Write $Q(u,v,w)$ for the assertion that $(1,u,v,w)$ is P, and $R(u,v)$ for the corresponding three-pile assertion. For $x=3a$ with $a\ge4$ even, it suffices to check

$$
Q(a,3a,7a-2),\qquad Q(x,3x,7x-2).
$$

If $4\mid a$ also check $Q(x,4x,4x-2)$. All these tests ask for P. For $a=6$, they reduce to the two games $(1,6,18,40)$ and $(1,18,54,124)$. Their outcomes determine a sufficient condition for the entire family with $x=18$.

[SeedFamily.shortTest](SeedFamily.lean) is this implication. Its more general version, `unboundedAt`, allows a common positive even offset $h<a$ in place of 2. In that version one needs $Q(a,3a,7a-h)$, $Q(x,3x,7x-h)$ and either $\neg R(x,h)$ or $Q(x,4x,4x-h)$. The first alternative is automatic for $h=2$ and $a\equiv2\pmod4$. An individual failed sufficient test does not disprove the conclusion.

## What happens at every other even scale

Fix **any positive even** $x$. The admissible positive values of $c$ form an initial interval, possibly empty or infinite, independent of the common factor $d$. More precisely,

$$
\{d,dx,4dx,8cdx\}\text{ is good}
\quad\Longleftrightarrow\quad
\forall i\in\{1,\ldots,c\},\ \neg Q(x,4x,8ix-1).
$$

This is [TailFour.fourthGood](TailFour.lean). In particular a single success at $c$ certifies every smaller positive multiplier. A failure, if one occurs, can never be followed by a success. We do not exhibit a failing scale for this family.

For fixed $x$, combining this interval property with a finite-state argument gives [a single sufficient and necessary test](TailTest.lean) for success at **every** $c$. One can test any point inside a certified periodic tail. An explicit universal choice is

$$
c=2^{4x(x+1)(4x+1)}.
$$

The universal point is much too large for brute force. The small tests above avoid it for the listed scales.

[Proof of the interval property and the finite-state bound](prefix-proof.md) · [Proof of the two-scale test](two-scales.md)

## Verification and attribution

The game is Roland Bacher’s. The formal rules follow Sudharsan Rajendiran’s statement for [Left to Solve](https://lefttosolve.com/p/mo-401753). The proof reuses the unit-anchor classification studied by UlteriorAI, Ho2ru’s parity rules and ratio-two family in [note 2625693](https://lefttosolve.com/api/desk/board?problem=mo-401753), and the repository’s earlier work on [even scales](even-chains.md). The quantitative finite-state argument builds on [Yuanhongde Wang’s extension theorem](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm/518491#518491) and the fixed-core recurrence also studied by [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/blob/1f43f2f56d7e04782698f1c5e02177b4b6489d57/results/bacher-subtractive-euclid-maximal-triple/PROOF.md). See also [Wang’s implementation notes](https://github.com/zianyan233/mo-open-problems-notes/blob/ecf798486003fe5f9180364b9d18e3ba8e11fba7/mo-401753/report.md). The finite-state bound and the two-scale test are separate proofs. Neither relies on priority over other work.

This is AI-assisted work under gitfalconhub. A search for periodic reply strategies suggested using an intermediate pile at four thirds of the scale. The general proofs do not assume a pattern inferred from that search.

* [General axiom report](seed-axioms.txt). The general results use only standard Lean axioms or a subset.
* [Finite application report](seed-example-axioms.txt). One additional native decision checks candidate replies for the finite starting positions. The helper that proposes replies is free to make mistakes. [ReplyTable](ReplyTable.lean) requires all entries to be positive positions and every legal move out of an entry to admit a reply back to the table. Two moves strictly decrease the sum of the piles, proving that each entry is P. Each required starting position must belong to the table.
* [Separate C++ check](seed_check.cpp). This program generates all legal moves from four explicit slots. It checks 58 starting positions counting repeated uses and compares the third-row and prefix statements with direct play for even scales 2 through 22. These are finite checks. The quantifiers over all positive last multipliers and common factors come from the Lean proof.

Use the repository’s existing Lean 4.33.1 and Mathlib pin. The [frontier script](replay.sh) includes the new modules. Run from the Mathlib project.

```sh
lake env sh /absolute/path/to/Bacher-game/frontier/replay.sh
```

For the separate direct check run the following from this directory with assertions enabled.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -Werror seed_check.cpp -o seed_check
./seed_check
```
