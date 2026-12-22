# Exact scope of the interval starting condition

For every positive integer k, let a=2k. The [interval transfer](six-classes.md) starts at b=1 **if and only if k is 1, 2, 3, 4, or 7**. Thus the supported anchors are 2, 4, 6, 8 and 14. This classifies one proof method in [Bacher’s game](https://mathoverflow.net/questions/401753). Other anchors may admit different arguments.

## Reduction to pairs

Write P for a losing position. The one-anchor law gives P(2k,1,n) exactly when n is even and P(2k,n) holds. By scaling, P(2k,2j) is equivalent to P(k,j). For j=0 modulo 2k use 2k as a positive representative throughout.

Subtracting k shows that the pair indicator alternates under a shift by k, so precisely k of the 2k residues are occupied. Residue 0 is occupied and residue k is empty. The b=1 row therefore has the required shape if and only if the occupied pair residues form a single interval of length k on the cycle modulo 2k. There are no optional odd occupancies in this row.

For k>1, both P(k,1) and P(k,k−1) hold precisely when k is even. The first follows by subtracting ones. For the second, subtract k−1 from k and use the first. For even k a full interval must contain both 1 and k−1, and avoid k. It must begin at 0. For odd k>1 it must avoid 1 and include 0, so it ends at 0. Conversely either prescribed half determines such an interval by alternation. The equivalent condition, including k=1, is therefore

    P(k,n) holds exactly when k is even, for every 1 ≤ n < k.

## Classification

**Even k.** If k=2j, testing n=2u and scaling gives P(j,u) for all 1≤u<j. If j>1 then u=1 forces j even, so the same condition descends to j. An odd factor greater than one is impossible. No power of two from 8 onward can pass, since descent would reach 8 and P(8,3) fails. The survivors are 2 and 4.

**Odd k.** Assume k≥5. Failure of P(k,2) forces k≡3 modulo 4. Failure of P(k,4) then forces k≡7 modulo 8, since P(3,4) holds. If k>12 the three remaining residues modulo 24 all give a contradiction.

| k mod 24 | Test n | Occupied pair after reducing k modulo 2n |
|---|---|---|
| 23 | 3 | P(5,3) |
| 15 | 6 | P(3,6) |
| 7 | 12 | P(7,12) |

Hence only 1, 3 and 7 survive among the odd k. Direct subtraction verifies all five survivors.

## New restriction on odd members

Suppose d>0, S is good, d(2k) and db belong to S, k is in the list above and b≡1 modulo 4k. Among all normalized n with dn in S, n odd and n≥b(6k+b), there is a single arc of at most k−1 consecutive odd residues modulo 4k containing every such n. For k=1 this arc is empty.

Indeed b is reached in an even number of steps from the b=1 row, so the phase r is even. The only possible odd sites are r+2k+1+2i with 0≤i<k−1, since b≡1 modulo 4k. Two odd members in the specified tail cannot differ modulo 4k by 2k−2, 2k, or 2k+2. For anchor 8 this rules out 1 and 7 together, and 1 and 11 together, modulo 16. For anchor 14 it rules out 1 and 13 together, and 1 and 17 together, modulo 28.

## Lean sources

The proof uses the same game conventions, one-anchor attribution and scaling results as [the sixfold discussion](six-classes.md), plus `PairWindow.shift_pair` in `Reflect.lean` and `BacherScaling.scale_iff` in `Scaling.lean`. After `RayShape.lean`, compile `SeedPairs.lean`, `SeedBase.lean`, `SeedList.lean` and `SeedArc.lean` in order. The main results are `BCert.RaySeed.exact_list`, `all_rows`, `odd_arc` and `across`.
