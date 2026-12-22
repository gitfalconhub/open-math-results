# The first good pair with no larger multiple extension

In [Bacher's game](https://mathoverflow.net/questions/401753), a P position is a loss for the player to move. Call a set good if every nonempty finite subset is P. For $0<a<b$, ask whether a good pair $\{a,b\}$ can be extended to a good set $\{a,b,kb\}$ for an integer $k\ge2$.

**The least possible $b$ for failure is 12. The only failure at that size is $a=7$.** Ordinary additions can still work. For instance $\{7,12,26\}$ is good.

**Prior work.** [Left to Solve board note #2764487 by yuka30240](https://lefttosolve.com/api/desk/board?problem=mo-401753) already identifies $(7,12)$, gives its period-24 triple mask from column 30 and explains the obstruction to sufficiently large multiples, including scaled copies. Checking column 24 covers the remaining even multiple. The arguments below give the minimum and uniqueness by checking earlier pairs and sharpen the start of the triple period to column 18. The fixed-row method also appears in [Toolbloxindex's work](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang's answer](https://mathoverflow.net/a/518491). No priority claim is made.

## Why no larger multiple works

For odd $k$ the pair $(12,12k)$ alone fails. The forced play takes exactly $k$ moves, including the final deletion. For even $k$ the **triple** $(7,12,12k)$ fails by the following certificate.

Write $R_{u,v}(n)$ for the P bit of the multiset $(u,v,n)$, allowing equal heaps. In the table each word gives the twelve bits in columns $18$ through $29$. Direct subtraction gives the same word in columns $42$ through $53$.

| Fixed heaps | Both windows |
| --- | --- |
| 1, 1 | `010101010101` |
| 1, 2 | `001000100010` |
| 2, 3 | `010001000100` |
| 2, 5 | `001000100010` |
| 5, 7 | `110100000101` |
| 7, 12 | `000010001000` |

For $n\ge30$, the two moves reducing the largest heap read columns $n-u$ and $n-v$ of the same row. A move on the fixed heaps reads column $n$ of the preceding row, with the pair $(1,n)$ used before the first row. The new bit is 1 exactly when all three child bits are 0. The pair row has period 2, and both delayed columns are at least 18. Induction on $n$, processing each column in table order, proves equality at $n$ and $n+24$ for all $n\ge18$.

The last row has P residues $\{2,8,11,12,13,16,22\}\bmod24$. This excludes every positive multiple of 24. These are residues of the triple alone. Good extensions also need all the pair tests. The 24-bit word has no shorter rotational symmetry, so its least eventual period is 24. Columns 17 and 41 disagree, so no eventual period can start at or before 17. Indeed any such period $p$ would identify column 17 with column $17+24p$, which agrees with column 41.

For every $d>0$ scaling all heaps by $d$ preserves moves and equalities. Thus $\{7d,12d\}$ admits no larger multiple of $12d$ and still admits $26d$.

## Minimum and uniqueness

Each entry $(a,k)$ gives the smallest working multiplier. The table lists every good pair through $b=12$. The dash is the obstruction just proved.

| $b$ | $(a,k)$ |
| --- | --- |
| 2 | (1,2) |
| 3 | No good pairs |
| 4 | (1,2), (2,2), (3,4) |
| 5 | (2,4), (3,2) |
| 6 | (1,2), (3,2), (5,2) |
| 7 | No good pairs |
| 8 | (1,2), (2,2), (4,2), (6,4), (7,8) |
| 9 | (2,8), (4,2), (5,4), (7,4) |
| 10 | (1,2), (3,4), (4,4), (5,2), (6,2), (7,4), (9,2) |
| 11 | (3,2), (4,8), (7,2), (8,2) |
| 12 | (1,2), (2,2), (3,2), (5,6), (6,2), (7,–), (9,4), (10,2), (11,4) |

Run `python3 -B check_least_pair.py` with assertions enabled. The [independent checker](check_least_pair.py) enumerates legal moves directly and checks all nonempty subsets of the proposed extensions. Separately it computes fixed-heap rows and compares 6,864 triple outcomes. The 66 candidate pairs contain 38 good pairs. All 37 positive witnesses lie at or below column 88, attained by $(4,11,88)$. The periodicity certificate itself needs only column 53. The table’s smallest-multiplier entries are computed by direct enumeration. The conclusion about minimum and uniqueness has a separate Lean proof.

## Lean verification

[LeastPairSeeds](LeastPairSeeds.lean), [LeastPairRows](LeastPairRows.lean) and [LeastPairPeriod](LeastPairPeriod.lean) certify the row, the obstruction on all multiples of 24, and the optimal start and period for the triple. The certificate uses the established anchored rule at 1 and legal replies in the small initial columns.

[LeastChoices](LeastChoices.lean) proves a multiplier between 2 and 8 for every other good pair through 12. It checks the seven subsets for each admitted choice, using [ScaledTests](ScaledTests.lean) for the singleton and pair reduction. It also verifies that 26 and 40 individually extend 7 and 12.

In [LeastPair](LeastPair.lean), `BCert.LeastPair.unique` gives the classification at every common scale. The theorem `avoid` excludes a larger multiple in any good set containing the scaled pair. These declarations use only standard Lean axioms. For the proof replay see the [guide](README.md#verification-and-replay).
