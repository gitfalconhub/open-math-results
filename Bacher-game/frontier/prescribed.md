# Keeping a prescribed finite seed

This extends the compatible-residue reduction for [Roland Bacher’s game](https://mathoverflow.net/questions/401753). Fix a finite seed A and select any collection K of subset sizes. A set is good at K if every nonempty finite subset with size in K is a loss for the player to move.

**Criterion.** A is contained in an infinite positive set good at K if and only if both of the following hold.

1. A is already good at K.
2. There is a compatible system of residues ξ and a positive set S containing A with these properties.
   * Every congruence neighborhood of ξ contains arbitrarily large members of S.
   * For every finite C contained in S with |C|+1 in K, every congruence neighborhood of ξ contains arbitrarily large x for which the multiset consisting of C and one additional heap x is a loss.

The added heap x in the core test need not be in S. Only A must already be good at K. The proof shows that the infinite extension can be chosen inside this very S and still accumulate at ξ. Taking K to select every size gives the all-subsets question with a prescribed seed. Taking A empty recovers unrestricted existence.

## Argument

For the forward direction take a compatible accumulation point of the infinite set by diagonal extraction. For a fixed C, choose a sufficiently large element of that set in the given neighborhood. Choosing it above every member of C avoids repetitions and the subset property supplies the desired loss.

Conversely fix the phase and S as in the criterion. For each fixed finite C, the one-new-heap outcome is eventually periodic. If it is a loss arbitrarily close to ξ, it is a loss everywhere in a suitable congruence neighborhood beyond a threshold. A finite collection of such conditions can be met simultaneously by shrinking the neighborhood and increasing the threshold.

Choose increasingly large terms from S, above all the seed elements, approaching ξ. When the preceding term is b, enforce every applicable core condition among members of S bounded by max A + b, taking max ∅ to be zero. Use b=0 for the first choice. Any selected subset entirely inside A passes by the first condition. Every other selected subset has a largest new member. Its deletion leaves one of the cores already tested when that member was chosen. This proves the assertion while retaining the seed.

## Scope and provenance

The criterion makes no assumption about how the compatible residue system is produced. Existence of the required phase and set remains unresolved in general. This proof does not use the separate written arithmetic classification of pair phases.

The Lean construction adapts the selection and maximum-element arguments in the project’s `PairLimit.lean`, `ArityLimit.lean`, and `ExtractLimit.lean`. It uses the original game convention formalized by Sudharsan Rajendiran. For fixed-core periodicity and prior phase discussions see the attribution in the corresponding compatible-residue package, including [Wang’s answer](https://mathoverflow.net/a/518491), [Toolbloxindex’s recurrence](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and the [Left to Solve discussion](https://lefttosolve.com/api/desk/board?problem=mo-401753).

After `ExtractLimit.lean`, compile `SeededLimit.lean` followed by `PrescribedSeed.lean`. The main theorems are `BCert.Residues.thin_with_seed`, `preserve_iff`, `prescribed_phase_iff`, `prescribed_iff` and `prescribed_bacher_iff`. The hypotheses allow the empty seed, arbitrary K, and all positive members of a prescribed seed regardless of size.
