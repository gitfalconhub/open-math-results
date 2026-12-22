# Every starting set through 16

In [Bacher's game](https://mathoverflow.net/questions/401753), call a set of positive integers good when every nonempty finite subset is losing for the player about to move. A choice for $S$ is a fresh positive integer $x$ for which $S\cup\{x\}$ is good. **Only the starting set is restricted to $1,\ldots,16$. The new integer may be arbitrarily large.**

## The first finite, nonempty lists of choices

If every member of $S$ is at most 15 and there is even one choice, there are infinitely many individual choices. This stops being true at 16. Exactly two starting sets in the range have a finite, nonempty list.

| Starting set | Every possible choice | Why the two choices cannot be used together |
| --- | --- | --- |
| $\{3,12,16\}$ | $64,96$ | The pair $64,96$ fails. |
| $\{5,12,16\}$ | $160,192$ | The triple $12,160,192$ fails. |

Each of these starting sets therefore has exactly three good supersets, counting itself. The two four-element supersets in each row are maximal among **all** positive good sets. In particular, [the triple $12,16,96$](scales.md) has infinitely many choices, yet adding $3$ closes off every further choice.

## Counts

| Size of starting set | Good sets | No choices | Finite, nonempty choices | Infinitely many choices |
| --- | ---: | ---: | ---: | ---: |
| 1 | 16 | 0 | 0 | 16 |
| 2 | 60 | 0 | 0 | 60 |
| 3 | 34 | 8 | 2 | 24 |
| 4 | 5 | 0 | 0 | 5 |
| 5 | 1 | 0 | 0 | 1 |
| 6 through 16 | 0 | 0 | 0 | 0 |
| **Nonempty total** | **116** | **8** | **2** | **106** |

The empty set also satisfies the condition vacuously. Its choices are all positive integers. The Lean table includes that row and counts 117 starting sets.

The eight maximal starting sets are

$$
\{1,6,8\},\ \{2,5,9\},\ \{3,5,10\},\ \{3,11,16\},
$$

$$
\{8,11,16\},\ \{1,12,16\},\ \{2,12,16\},\ \{8,13,16\}.
$$

Every starting set in the table of size at least four is a subset of $\{1,2,4,8,16\}$. The existence of infinitely many individual choices does not guarantee that they can be combined.

## Proof outline

1. **Completeness.** A nonempty good set stays good when its largest member is removed. Starting with the empty set, check every way to append a larger member at most 16 to any listed set. Each result must either appear in the list or fail a game test on a nonempty subset. Induction on the descending list shows that no good set is missing.
2. **Unbounded cases.** For each of the 60 pairs, each of the 24 triples with unbounded choices and the five powers of two, give a threshold, a modulus and one successful residue. Every sufficiently large integer in that residue works. The other unbounded cases follow by taking subsets. The actual witnesses are in [PairSixteen](PairSixteen.lean), [TripleSixteen](TripleSixteen.lean) and [PowerSixteen](PowerSixteen.lean).
3. **Finite cases.** For every positive integer below a threshold the program checks the complete list of successes, skipping the numbers already present. Beyond the threshold, every residue has a failing subset. In both steps the result refers to the original game, including all nonempty subsets.
4. **Simultaneous choices.** [TripleConflict](TripleConflict.lean) certifies the two failures in the first table. [TripleSupersets](TripleSupersets.lean) proves the resulting exact descriptions of both families of good supersets, without any bound on added elements.

The periodic certificates use the recurrence at a fixed list of smaller piles. Subtractions within that list give smaller lists of piles or a smaller sum. Subtracting one of the fixed piles from the variable pile points to an earlier column. A certified losing position must have every option certified winning. A certified winning position needs only one certified losing option. Other positions may be left unmarked. Checking one complete starting period and all the specified transitions is sufficient by induction on the pile sum.

## Formal statements

* [SixteenAll](SixteenAll.lean) contains `all_seeds`, `every_start`, `first_nonempty` and `below_sixteen`. These are set statements with no hypothesis on the size of the starting set. The addition quantifiers range over all positive integers.
* [SixteenFamily](SixteenFamily.lean) gives the sizes and verifies the individual entries. [SingleFrontier](SingleFrontier.lean) proves the completeness argument. [TripleClass](TripleClass.lean) states the classification for triples alone.
* [SingleBook](SingleBook.lean), [SingleRule](SingleRule.lean), [SingleTable](SingleTable.lean) and [PartialCycle](PartialCycle.lean) prove the checkers sound using standard Lean axioms. [SingleBuild](SingleBuild.lean) proposes tables and labels. It has no assumed correctness property. Eight new finite checks use `native_decide`, so the numerical conclusions rely on Lean's native evaluator. See the [replay guide](README.md) and [axiom reports](axioms.txt).

## Independent computation

Run `python3 cycles16.py` with Python 3.9 or later. The [independent program](cycles16.py) inspects all 65,536 subsets using deletion of single members. For each successful starter, it follows the full outcomes until every internal option returns to the same phase and the finite memory repeats. It prints one JSON object per seed. The fields `early` and `residues` describe the choices below `start` and from `start` onward, respectively. The latter use the given `period`. This calculation agrees with every finite list and every progression used above. Its output with LF endings has SHA-256 `ae85687680b644dfd0ef0710cc8f30f39b34d3aae6177c0ea392bc66745326f4`.

## Prior work and scope

[Yuanhongde Wang](https://mathoverflow.net/a/518491) established effective eventual periodicity for fixed finite starting sets, gave the maximal example $\{1,6,8\}$ and reported the 113 eventual residue classes modulo 6720 for $\{1,2,4,8,16\}$. The independent calculation reproduces those cases. See also Toolbloxindex on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753) for the fixed-pile recurrence. The game conventions follow Sudharsan Rajendiran's formal statement.

This AI-assisted work by gitfalconhub gives the classification for the starting interval and its Lean verification. No claim of priority is made. The original question about one infinite good set remains open in this work.
