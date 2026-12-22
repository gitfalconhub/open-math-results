# Transferring an interval of occupied residues

This proof explains the additional restriction beyond forbidden differences in [Bacher’s game](https://mathoverflow.net/questions/401753). It concerns P positions, where the player about to move loses.

Fix k≥1, write a=2k and take b≡1 modulo a. The [period theorem](even-rays.md) makes the row P(a,b,n) periodic with period 4k for n≥b(3a+b). Treat its tail as a set of occupied residues modulo 4k. For a chosen phase r, use index i to represent the residue r+ib. This parametrizes the full cycle because b is odd and coprime to a.

## Shape and transition

For 0≤ℓ<k consider the following shape in those coordinates.

* The positions 0,2,…,2k−2 are occupied.
* Exactly the first ℓ odd positions in the upper half are also occupied. These start at 2k+1.
* All remaining positions are empty.

Assume that the preceding row with second pile b−2k has this shape at phase r. The step below applies for b>2k. In the new coordinates the old even indices are unchanged. Its odd indices move by 2k, because i(b−2k) differs from ib by an odd multiple of 2k precisely when i is odd. Thus its extra occupancies now lie at 1,3,…,2ℓ−1.

Let V denote the new row. Its losses obey a NOR recurrence with inputs the old row at the same residue, V at the preceding index, and V at the opposite index. All lower even sites are blocked. Set

    A(j) = V(2j+1)
    D(j) = V(2k+2j)
    P(j) = V(2k+2j−1).

The local symbol P(j) denotes a single indexed bit. For 0≤j<k the recurrence gives

    A(j) = [j≥ℓ] AND NOT P(j+1)
    D(j) = NOT P(j)
    P(j+1) = NOT A(j) AND P(j).

Hence P is nonincreasing. Also P(0)=A(k−1)=NOT P(k), since ℓ<k. There is exactly one drop, at some t with P(t)=1 and P(t+1)=0. The third equation forces A(t)=1, so ℓ≤t. Consequently A(j) is true exactly for j≥t, D(j) exactly for j>t, and the upper odd bit P(j+1) exactly for j<t.

Reading these bits from index 2t+1 gives the same shape. The new phase is r+(2t+1)b and the new optional length is k−1−t. The argument includes ℓ=0. At k=1 the unique possibility is ℓ=t=0 and there are no extra positions in either row.

This transfer is conditional on the preceding row’s shape. A separate base check is necessary for each anchor. For example a=10 already fails the required interval shape in its b=1 row.

## The sixfold consequence

At a=6 and b=1 the occupied residues are 8,10,0 by the one-anchor law and the pair test. The phase starts at 8 and ℓ=0. Every step flips the parity of the phase, since b and 2t+1 are odd. For b≡1 modulo 12 the phase is therefore even, and the only possible odd residues are r+7 and r+9 modulo 12. They differ by two and cannot contain both 1 and 5.

Thus if a good set containing 6 has a witness b≡1 modulo 12, it cannot have both a member 1 modulo 12 and a member 5 modulo 12 beyond b(18+b). At every scale d>0 this applies to the set of normalized multiples of d whenever 6d belongs to the original set.

Putting this together with [the earlier four lists](forbidden-differences.md), every good set containing $6d$ has a single list containing the residues modulo 12 of all sufficiently large $n$ with $dn$ in the set. The three possibilities are {0,8,10}, {1,8,10} and {5,8}. They are upper bounds on which residues can occur together.

See [RaySymbolic](RaySymbolic.lean), [RayLink](RayLink.lean), [RayShape](RayShape.lean) and [RayFinal](RayFinal.lean) in order. The final theorem is `BCert.RayGap.six_classes`. The [axiom audit](axioms.txt) records only standard Lean axioms for this theorem.

## Why the shape alone does not yield a single residue

The periodic equations admit a path from the true b=1 mask through masks supporting several admissible classes. The rows in the table solve those equations alone. No claim is made that the actual finite game chooses this path.

| b | Occupied residues modulo 12 |
|---:|:---|
| 1 | 0, 8, 10 |
| 7 | 7, 9, 11 |
| 13 | 0, 2, 4 |
| 19 | 1, 3, 11 |
| 25 | 4, 6, 8 |
| 31 | 3, 5, 7 |
| 37 | 1, 6, 8, 10 |
| 43 | 3, 4, 5, 7 |
| 49 | 1, 6, 8, 10 |

The last two masks can repeat. In particular the shape and tail recurrence do not themselves rule out the classes 1,8,10. The small independent [script](check_symbolic.py) verifies this loop and checks all optional lengths and both orientations for 1≤k≤4 against the original residue recurrence.
