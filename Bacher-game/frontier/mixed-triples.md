# A single window for pairs and mixed triples

Consider a finite positive seed S in [Roland Bacher's game](https://mathoverflow.net/questions/401753). Call x an aligned hit when x is positive, every nonempty subset of S ∪ {x} loses for the first player, and 2a divides x for each a in S. The divisibility makes x larger than each a.

Suppose the unrestricted single-addition test is periodic with period p > 0 for inputs at least N. Put T = max(1,N). The following are equivalent.

1. At least one aligned hit occurs in the p integers from T through T+p−1.
2. There are infinitely many aligned hits.
3. There exists a fixed infinite set A of aligned hits with the following property. Pick a finite subset F of A, label every x in F either P or N, and specify any lower bound. There is a y in A larger than that bound and all elements of F. For each x in F, the pair {x,y} and **every** triple {a,x,y} with a in S have the label assigned to x.

The period p need not be minimal. The earlier all-seed periodicity theorem supplies some N and p. This statement does not supply a practical upper bound on their size.

## Why one original period suffices

An aligned hit at any z ≥ T forces the least common multiple of the numbers 2a to divide p by `BCert.common_factor` in `FullPeriod.lean`. Apply this at whichever of x and x+p is an aligned hit. Its divisibility conditions transfer to the other endpoint, and the ordinary single-addition test gives the same result there. Thus aligned hits themselves repeat with p. Reduction modulo p from T proves the finite test.

The graph extension argument in `PairExtension.lean` now applies to the aligned-hit predicate. If 2a divides both x and y, divide all three heaps by a. The two heaps beside the unit anchor are even. The scaled triple theorem says that their pair outcome equals the anchored triple outcome. This works simultaneously for every anchor in the seed.

For a P label, the two individual additions, the new pair, and all triples with two new heaps and one old heap pass. Tests containing both new heaps and at least two old heaps remain outside this argument. No conclusion about an infinite set passing every finite-subset test follows.

## Sources and scope

`MixedExtension.lean` imports the graph proof, the existing period-divisibility theorem, and `BacherTriple.scaled_triple_outcome`. The unit-anchor reduction was studied in [UlteriorAI's earlier work](https://github.com/lefttosolve2/open-math-agents/pull/157099). The [pair construction and prior work](pair-universality.md) give the congruence and periodicity background. This is an application of those results.

The formal statements are `BCert.aligned_triple`, `BCert.aligned_period`, `BCert.mixed_iff`, and `BCert.mixed_window_iff`.
