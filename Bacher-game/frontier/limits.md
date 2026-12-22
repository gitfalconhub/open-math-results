# From residue tests to genuine infinite sequences

This is a formal reformulation of [Bacher's question](https://mathoverflow.net/questions/401753). It uses the game's ordinary finite-subset predicate. The problem of finding or excluding a suitable family of tail tests remains open.

## Statements

A value of `BCert.Residues` gives a compatible residue for every positive modulus. Values at modulus zero are unused. A predicate is `Near` a phase when it holds on arbitrarily large positive integers in every congruence neighborhood of the phase. A predicate is `Stable` when it holds beyond a threshold throughout some neighborhood.

* `pair_limit_iff` characterizes when a given phase is the limit of an infinite increasing sequence of positive heaps with every pair P. For arbitrarily large x arbitrarily close to the phase, test just the pair consisting of x and the phase modulo 2x. The positive representative is the residue plus 2x, so a zero residue is a valid input to the game.
* `stable_of_periodic` proves that an eventually periodic test which is Near a phase is Stable there.
* `arity_limit_iff` handles any predicate K on cardinalities. To obtain a sequence with all the selected subset sizes losing, it suffices to find a set S which accumulates at the phase such that for every finite core C in S of size one below a selected size, the test on C together with a single extra heap is Near the phase. This condition is necessary as well. The tail test does not require the extra heap itself to lie in S. Periodicity makes it possible to choose such heaps from S after taking a sufficiently small neighborhood.
* `all_limit_iff` is the same statement for all sizes with `BCert.Good`.
* `extract` obtains a compatible phase from any infinite subset of the positive integers by diagonal thinning. `existence_iff` and `bacher_iff` consequently reformulate existence without any prior choice of phase.

For example, taking K to select sizes up to three yields a vertex-and-edge test on a set accumulating at the chosen phase. A singleton core gives a vertex test and a two-heap core gives an edge test. The empty core corresponds to the new singleton.

The [prescribed seed version](prescribed.md) also keeps any selected finite starting set. The [three forms](gcd-patterns.md) constrain the surviving sequences themselves.

## Verification and attribution

The source order is `PairLimit.lean`, `ArityLimit.lean`, `ExtractLimit.lean`. The first module imports `Reflect` and Mathlib. The later modules use the fixed-core periodicity theorem `BCert.row_periodic` through the existing dependency `AllSeeds`. The proof uses compatible finite residues directly. The strict Lean 4.33.1 checks passed. All displayed axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.

The game convention is credited to Sudharsan Rajendiran. Fixed-core periodicity was studied in [Toolbloxindex's recurrence](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Wang's MathOverflow answer](https://mathoverflow.net/a/518491). On the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), Ho2ru #2624936 and yuka30240 #2764475 proposed studying profinite phases. The latter's #2764521 and #2764545 discuss integer limits. This package concerns the general equivalence. See [the arithmetic classification](profinite-pairs.md) for a separate written argument. Its first case is [formalized](finite-support.md).
