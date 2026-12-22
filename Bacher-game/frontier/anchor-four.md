# A single eventual class at every fourfold anchor

Consider [Roland Bacher’s game](https://mathoverflow.net/questions/401753). A good set makes every nonempty finite subset a loss for the player to move. We prove a restriction on good sets. It does not decide whether an infinite one exists.

**Claim.** If a good set S contains 4d for a positive integer d, there is a single residue r in {0,1,3} such that every sufficiently large n with dn in S satisfies n ≡ r mod 8. The threshold and r can depend on S and d. The conclusion allows finitely many exceptions. It makes no assertion that every listed residue is realizable by an infinite set.

The existing twofold-anchor result in `Rigidity.lean` by the same project implies the even part of this claim. At d=1 all sufficiently large even members are multiples of 8. The extra content here is that the presence of arbitrarily large odd members forces just one odd class and excludes all sufficiently large even members.

## The row invariant

Write P for a losing position, and define V_b(n) = P(4,b,n). For b odd we prove that for some r with r ≡ floor(b/4) mod 2, the following hold beyond a threshold.

* V_b is true on r and r+2b modulo 8.
* It is false on all classes except possibly r, r+2b, r+5b.

Only these statements are needed. In particular we leave r+5b unrestricted.

The base b=1 follows from the existing one-pile-anchor triple law and P(4,n) iff n mod 8 < 4, itself an immediate subtraction recurrence. For b=3 the internal move leads to P(1,3,n), true exactly when n is odd. Thus odd columns of V_3 are blocked. For even n>7 the row must alternate at step four, since the other child V_3(n−3) is blocked. One class from each pair {0,4}, {2,6} is eventually occupied. Each such pair has the required form.

For odd b>4 and n>b+4 the three moves give

    V_b(n) = NOR(V_{b−4}(n), V_b(n−4), V_b(n−b)).

Use the preceding row’s phase r and index the eight classes by i, where n ≡ r+ib mod 8. Subtracting 4 changes index by four, subtracting b changes index by one. The preceding row is occupied at indices 0 and 2, possibly also 1, because 2(b−4) ≡ 2b and 5(b−4) ≡ b mod 8.

In the new row indices 0 and 2 are therefore eventually empty. At index 3 the rule reduces to V_b(n) = ¬V_b(n−4). This forces eventual alternation on the two indices 3 and 7. Indeed if V_b(n) is ever true sufficiently far out on index 3, it blocks n+4 and forces n+8 true. Otherwise every sufficiently late index 3 is false and index 7 is forced true.

The latter alternative is impossible. If 3 were empty, index 4 would be occupied, blocking 5. Then 6 would be occupied, blocking 7. Consequently index 3 is occupied and 7 and 4 are empty. Now index 5 satisfies the same reduced rule as index 3. Exactly one of 5 and 1 is eventually occupied.

* If 5 is occupied, it blocks 6, and only 3 and 5 are occupied. Take the new phase r+3b.
* If 1 is occupied, then 1 and 3 are occupied and only 6 could also occur. Take the new phase r+b.

Both choices switch parity, as required. This proves the invariant without enumerating orbits.

## From rows to good sets

First take d=1. Fix an odd member b. The pair test with 4 gives b ≡ 1 or 3 mod 8, so the phase r in the invariant is even. Every sufficiently large odd member passes the triple test and therefore belongs to the only possible odd class r+5b.

If odd members are unbounded, choose a new odd witness c in this tail. All sufficiently large odd members are congruent to c. Apply the same row invariant with c in place of b and phase s. An arbitrarily large odd member now forces s+5c ≡ c, hence s ≡ 4 mod 8. The two possible even classes 4 and 4+2c are both nonzero modulo 8. The existing twofold-anchor result excludes both. This proves the claim in the unbounded odd case. If odd members are bounded the same existing result gives residue 0.

For arbitrary d, apply the d=1 argument to the good set of n with dn in S, using the established scaling lemma `pull` imported by `Rigidity.lean`.

## Lean source order

The dependency is the project’s `Rigidity.lean` and its imports. The game definition is credited to Sudharsan Rajendiran. It uses the [one-anchor reduction by UlteriorAI](https://github.com/lefttosolve2/open-math-agents/pull/157099) and the [formal triple proof](../lean/README.md). In dependency order the new files are `FourTail.lean`, `FourMask.lean`, `FourSeed.lean`, and `FourCollapse.lean`. The last file includes axiom queries for `BCert.FourTail.shape`, `witness`, `collapse`, and `scaled`.
