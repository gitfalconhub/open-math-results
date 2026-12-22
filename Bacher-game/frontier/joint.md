# All good sets containing 3, 4 and 24

In [Bacher’s subtraction game](https://mathoverflow.net/questions/401753), a set of positive integers is **good** if the player to move loses on every nonempty finite subset. We classify all such sets containing $3,4,24$. No bound is placed on the other integers at the outset.

| Size | Good sets containing the triple | Inclusion-maximal sets among them |
| --- | ---: | ---: |
| 3 | 1 | 0 |
| 4 | 70 | 12 |
| 5 | 92 | 92 |
| All other sizes, including infinite | 0 | 0 |
| Total | 163 | 104 |

Here maximal means that **no positive integer anywhere** can be added while keeping the set good. For example $\{3,4,24,48,288\}$ is good and maximal. The same holds for the smaller $\{3,4,24,720\}$.

## How to read the list

Start with $3,4,24$ and choose zero, one or two more heaps.

* One extra heap may be $48i$ for any $1\le i\le70$.
* Two extra heaps must be $48i$ and $48j$ for an entry $(i,j)$ in the [list of 92 pairs](JointData.lean). Each listed pair works.
* A single addition is already maximal exactly for $i$ in $\{15,21,28,30,31,51,52,53,56,59,61,65\}$.

The earlier [single-addition result](seventy.md) proves the reduction to these seventy candidates. Any other positive outsider already fails a test with the original three. That is the step that turns the unbounded problem into a finite classification.

## Why no sixth heap works

Think of the seventy choices as vertices of a graph. Two vertices share an edge if the starting triple and both additions form a good five-element set. There are 2,415 possible edges. Each needs eight tests, one for each subset of the original three piles combined with both new piles. All subsets containing at most one new pile are already known to pass. The eight tests leave 92 edges.

Any three simultaneous additions must form a triangle. There are just six, and each includes vertex 1. We can rule out each triangle by showing a losing-position test fails on a subset.

| Vertices | A subset that fails |
| --- | --- |
| 1, 8, 50 | 3, 4, 48, 384, 2400 |
| 1, 10, 24 | 3, 4, 48, 480, 1152 |
| 1, 12, 26 | 3, 4, 48, 576, 1248 |
| 1, 16, 34 | 3, 4, 48, 768, 1632 |
| 1, 12, 58 | 24, 48, 576, 2784 |
| 1, 22, 60 | 24, 48, 1056, 2880 |

The last two checks use the equivalent positions obtained by dividing by 24. Since every set with more than two extra piles would have to contain one of these triangles, no larger set can pass.

## A restriction at every scale

For an arbitrary good set of positive integers containing $3d,4d,24d$, divide just its multiples of $d$ by $d$. The resulting set must appear in the catalog, since the rules commute with scaling. In particular at most five of its members are multiples of $d$. The condition leaves the other residue classes unrestricted by this test.

There is also a restriction on copies of this triple in the same good set. **For any two distinct scales $d,e$, the scale $d$ cannot even divide $24e$.** Suppose a second copy has scale $qd$ with $q>1$. Each of $3q,4q,24q$ must be an anchor or one of the seventy additions. This forces $q=48$ or $q=96$. In the first case vertices 3 and 4 would have to be adjacent. In the second case vertices 6 and 8 would have to be adjacent. Both edges are absent. Now suppose $d$ divides $24e$. Then $24e/d$ must be 3, 4, 24 or a multiple of 48. These alternatives force $d=8e$, $d=6e$, $d=e$ or $d$ dividing $e$, respectively. That exhausts all possibilities. In particular two distinct copies share no member, since each member of the second copy divides $24e$.

## How the checks work

A row stores one bit per possible value of the last heap. If the last heap is strictly largest, an internal move looks up another row at the same column, and subtracting from the last heap shifts the row by the amount subtracted. The union of all the resulting bits must be the complement of the original answers on that interval. Ties use the original move definition. A smaller last heap can exchange places with the larger one. The proofs explicitly check this symmetry before using it.

* [PackedBits](PackedBits.lean), [PackedCheck](PackedCheck.lean) and [PackedSound](PackedSound.lean) prove soundness of that test by induction on the total pile sum. These proofs use only standard Lean axioms. They do not assume that the [table builder](PackedBuild.lean) is correct.
* [JointPairTest](JointPairTest.lean) and [JointTripleTest](JointTripleTest.lean) construct and check finite tables in Lean. [JointGraph](JointGraph.lean) checks graph facts, counts and maximality within the concrete catalog. The numerical calculations use `native_decide`, so they depend on Lean’s native evaluator. The imported [first step](SeventyCheck.lean) has five additional named native checks. The classification uses four of them. The fifth checks an explicit winning reply for the earlier theorem.
* [JointSound](JointSound.lean), [JointLogic](JointLogic.lean), [JointCatalog](JointCatalog.lean) and [JointFinal](JointFinal.lean) connect the checks to the game and to arbitrary sets of positive integers. The statements `exact_catalog` and `exact_maximal` describe the two catalogs in both directions.
* [generate_plans.py](generate_plans.py) reconstructs [PackedPlans.lean](PackedPlans.lean). The [separate C++17 verifier](check_joint.cpp) keeps the three fixed coordinates labeled and checks every pair and each of the six obstructions independently. Its output is described below.

## Reproduction

Follow the [project guide](README.md) for the [Lean replay](replay.sh) and [axiom reports](axioms.txt). The joint checks use a single worker and may take substantially longer than the surrounding proofs. To reproduce the independent calculation from this directory run

```sh
c++ -std=c++17 -O3 check_joint.cpp -o /tmp/bacher-joint
/tmp/bacher-joint > /tmp/bacher-masks.txt
```

The output has 2,415 lines. Each contains $i,j$ and an eight-bit failure mask. Bit $r$ is set if the two candidate heaps fail with the subset selected by the binary digits of $r$ in the order $3,4,24$ from the least significant digit. The 92 zero masks correspond to the listed pairs. The program also checks the six failed subsets and exits with a nonzero status on any discrepancy. The SHA-256 of the output with LF endings is `3a160c7fb660e922b2726a3cc8da5d14b50dd6a9941c9804293931f80360a94c`.

This is an AI-assisted result by gitfalconhub, building on [Wang’s fixed-seed framework](https://mathoverflow.net/a/518491), the fixed-pile recurrence discussed by Toolbloxindex on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), and Sudharsan Rajendiran’s formal game conventions. No claim of priority is made. Sets that omit at least one of the three anchors are outside this classification. The existence of an infinite good set remains open in this work.
