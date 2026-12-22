# Finite support and the first remaining tests

Let $\xi$ be a compatible family of residues, with $F$ the primes at which some prime-power residue is nonzero. Write `NullTwo ξ` for the condition that every $2^k$ residue vanishes. `Near ξ P` means that every congruence neighborhood contains arbitrarily large positive integers satisfying $P$. `Stable ξ P` means that one congruence neighborhood satisfies $P$ above some threshold.

Assume $F$ is finite. Then $\xi$ is the limit of an increasing sequence of positive integers whose every nonempty finite subset is P if and only if both conditions below hold.

1. `NullTwo ξ` holds.
2. Some set $S$ of positive integers accumulates at $\xi$ and passes this test. For every finite $C\subset S$ of size **at least three**, there are arbitrarily large $t$ in every congruence neighborhood of $\xi$ for which $C$ together with the heap $t$ is P.

The extra heap need not be in $S$. The test on each core concerns every neighborhood separately. The fixed-core periodicity theorem turns each such condition into a stable condition, so a finite list of tests can be imposed together.

## Why the first three sizes disappear

For each prime in $F$ choose one prime power where the phase is nonzero. Congruence to $\xi$ at these finitely many powers forces every positive $x$ in that neighborhood to divide $\xi$. The residue modulo $2x$ can only be $0$ or $x$. The forced pair game gives P exactly for the zero residue. If the 2-adic component vanishes the zero residue is automatic. If it does not vanish a further fixed 2-power congruence forces the other residue.

Consequently the vanishing condition is necessary. Under it, recursively select terms in $S$ that approach the phase and match it modulo twice every earlier heap. Each selected term divides the phase with a spare factor of two, so $2x_i\mid x_j$ whenever $i<j$. Such a chain has P singletons, pairs and triples by the previously proved even-quotient triple theorem. These small tests also hold with a sufficiently late member of the chain as an extra heap. The other tests hold by condition 2. The general arity reduction now yields an actual good sequence.

The criterion leaves all larger core tests open. It gives no example of a set satisfying condition 2.

## Even-quotient chains for arbitrary limits

For any compatible $\xi$ say that an ordinary positive $x$ divides $\xi$ when $\xi$ is zero modulo $x$. No finiteness condition on $F$ is needed for the following versions.

* An increasing positive sequence with $2x_i\mid x_j$ for $i<j$ converges to $\xi$ for some choice of sequence exactly when `NullTwo ξ` holds and the ordinary divisors of $\xi$ occur arbitrarily far out in every congruence neighborhood of $\xi$.
* To require the resulting chain to be good as well, impose `NullTwo ξ` and require a set $S$ of positive integers meeting both requirements. Its members that divide $\xi$ must occur arbitrarily far out in every such neighborhood, and every finite core in $S$ of size at least three must pass condition 2 above.

Each member of a converging even-quotient chain divides its limit by testing later members modulo that member. The powers of two dividing the sequence grow without bound. Conversely if $x$ divides $\xi$ and all powers of two divide $\xi$, then $2x$ divides $\xi$. A new divisor chosen sufficiently close to $\xi$ is a multiple of twice every earlier one. For the good-set version one then applies the preceding selection argument, which only takes a subsequence. The two equivalences are `divisor_chain_iff` and `divisor_chain_all_iff` in [DivisorLimit.lean](DivisorLimit.lean).

For examples with infinitely many nonzero components, see [two limits distinguished by the modulus 7](pair-separation.md).

## Lean verification and dependencies

* `FiniteSupport.lean` imports `ArityLimit` and `Mathlib.Data.Nat.Factorization.Basic`. The audited conclusions are `stable_divides`, `pair_of_divides`, `stable_pair_sign`, `finite_support_near_iff` and `finite_support_limit_iff`.
* `ChainLimit.lean` imports `FiniteSupport` and the existing `BacherTriple`. The audited conclusions are `select_chain` and `finite_support_all_iff`. The size filter `fun n => 4 ≤ n` in `TailAt` is applied to the core size plus one.
* All seven statements are in `BCert.Residues`. Lean 4.33.1 checked each with warnings treated as errors. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The chain step uses `BacherTriple.even_ratio_pair` and `BacherTriple.even_quotient_chain_triple` from the existing Bacher game proofs. The tail argument uses the fixed-core periodicity approach discussed by [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang](https://mathoverflow.net/a/518491). For profinite approaches see Ho2ru #2624936 and yuka30240 #2764475 and #2764521 on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753). No claim of priority is made.
