# Forbidden differences after a witness

Consider [Roland Bacher’s game](https://mathoverflow.net/questions/401753). A good set S consists of positive integers such that every nonempty finite subset is a loss for the player to move. Write P for a losing position.

Suppose that d>0 and da, db belong to S. Let a≥2 be even, and take b>0 with b ≡ 1 or −1 modulo a. Then for all x,y≥b(3a+b) with dx,dy in S,

    x + b ≢ y (mod 2a).

One witness db suffices even if no subsequent member is congruent to it. This is a necessary condition for goodness. It does not require that the whole set be infinite.

## Why the gap is forbidden

Normalize the multiples of d using the established scaling lemma. Work in the resulting good set. The threshold exceeds a+b, so both triples (a,b,x) and (a,b,y) are formed from three distinct members. They are both P positions. By the [period theorem for the two residue classes](even-rays.md), P(a,b,n) has period 2a from n=b(3a+b) onward. If x+b and y are congruent modulo 2a, the triple (a,b,x+b) is therefore P. Subtracting b from x+b is a legal move to the P position (a,b,x), a contradiction.

## Sixfold anchors

Suppose 6d belongs to S. For all sufficiently large n with dn in S, a single one of these four lists contains every residue n mod 12.

* {0,8,10}
* {1,8,10}
* {1,5}
* {5,8}

The pair test P(6,n) gives the classes 0,1,3,5,8,10 by subtracting six. The existing twofold-anchor theorem `BCert.Two.anchor` removes class 3 eventually. If class 5 occurs arbitrarily far out, one such witness forbids the pairs of classes {0,5}, {5,10}, and {1,8}. Only 5 and at most one of 1 and 8 can persist. Otherwise 5 disappears. If 1 persists, one such witness forbids {0,1}, leaving 1,8,10. If neither 1 nor 5 persists, only 0,8,10 remain.

The [transfer proof](six-classes.md) removes the need for the list {1,5}. If both residues were present arbitrarily far out, a single witness in class 1 would exclude their coexistence. The resulting three-list conclusion is an upper bound on the possible classes. It does not establish whether two allowed classes can actually persist together in an infinite good set.

## Lean dependencies and provenance

The game convention follows Sudharsan Rajendiran’s Lean statement of Bacher’s question. The proof uses the project’s earlier `Rigidity.lean`, scaling and pair lemmas, and the triple-period theorem `BCert.EvenRay.period_sharp`. Compile `RayResidue.lean` then `RaySix.lean`, and finally `RayExclusions.lean` after `EvenRay.lean`. The final file states the explicit threshold in `BCert.RayGap.separated`, the scaled restriction in `scaled`, the recurrent-class test in `excludes`, and the four-list conclusion in `six`.
