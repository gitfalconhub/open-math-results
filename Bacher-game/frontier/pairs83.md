# How soon can a starting pair run out of choices?

In [Bacher’s game](https://mathoverflow.net/questions/401753), a good set consists of positive integers and every nonempty finite subset is a loss for the player to move. An **addition** is a positive integer outside a starting set that leaves the enlarged set good. We count each choice separately. A number smaller than either original pile can qualify.

**83 is the least possible larger member of a good pair with only finitely many additions.** The pair {4, 83} has exactly 60. Every good pair in 1–82 has infinitely many. [PairHorizon.lean](PairHorizon.lean) proves both halves in `least`.

An infinite list of choices for a single step still need not lead to an infinite good set. Three examples below the threshold show why.

## The first three failures of a necessary test

If a good set contains $a>0$, all its sufficiently large members $x$ satisfy

$$a\mid 2x\quad\Longrightarrow\quad 2a\mid x.$$

This is [Two.anchor](Rigidity.lean). For each starting pair, ask whether arbitrarily large additions satisfy this condition at **both** original members. The theorem `obstruction` proves that failure precludes every infinite good superset. The converse is not assumed.

Among the good pairs with larger member at most 82, exactly three fail this test. All three have infinitely many individual additions. Their exact rules have the following least starting indices and least positive periods.

| Pair | First periodic index | Period | Passing residues per period |
| --- | ---: | ---: | ---: |
| {4, 65} | 473 | 520 | 33 |
| {4, 73} | 513 | 584 | 37 |
| {4, 81} | 545 | 648 | 41 |

For each pair, every addition from the indicated index onward is 2 modulo 8. Then $4\mid 2x$ but $8\nmid x$. For example, {4, 65} admits every $522+520t$ for $t\ge 0$. No infinite good set can contain this pair, even if it makes other choices first. The certificates [ExtensionExamples](ExtensionExamples.lean) and [PairExceptions](PairExceptions.lean) contain the exact masks. Theorems `gate_iff` and `contrast` in [PairHorizon](PairHorizon.lean) give the classification and its consequence.

The number 65 is the first failure of **this test**. Whether a different argument could rule out a smaller pair is a separate question. At a scale $d>0$, a good set containing $4d,65d$ has only finitely many members divisible by $d$. Other members need not lie on this grid.

## All 60 choices for {4, 83}

```text
17 27 59 66 114 131 170 171 179 194
210 211 225 234 242 250 251 257 258 265
275 280 283 291 297 312 313 331 336 337
344 345 347 353 360 370 376 377 400 402
408 410 416 424 433 434 441 449 456 457
464 489 496 497 536 560 568 576 600 616
```

The proof excludes every integer from 617 onward. It makes no claim of uniqueness of the pair at 83. See [ExtensionBounds.lean](ExtensionBounds.lean), in particular `sixty`.

## Another threshold for starting sets of any size

The set {2, 4, 17} has just one addition, 8. No good starting set contained in 1–16 has precisely one addition. This follows by applying the [earlier classification](sixteen.md) to the uniqueness hypothesis. Theorems `only_eight`, `lower` and `attained` in [ExtensionBounds](ExtensionBounds.lean) give the result. The earlier work of **snowmanonice** on [Left to Solve](https://lefttosolve.com/api/desk/board?problem=mo-401753), note 1075792, already covers maximality of {2, 4, 8, 17} and studies the related triple. Maximality alone does not imply uniqueness of the addition to the triple.

## How finite checks cover every possible addition

1. Fix all piles except one. Above the largest fixed pile, a move either decreases the variable by a fixed pile or makes a move within the fixed piles. The latter gives a different row with smaller fixed sum.
2. [LocalWindow](LocalWindow.lean) checks an initial table against the actual game moves, then checks a period for each row using only that row and its immediate dependencies. It verifies that the packed bits represent the proposed periodic sequence. Past the checked window the same move equation repeats, so the proof applies to arbitrarily large piles. [LocalBuild](LocalBuild.lean) supplies candidates.
3. For each good primitive pair, [PairData](PairData.lean) supplies a successful addition in a repeating region. [PairRecovery](PairRecovery.lean) gives a whole progression from this witness. Scaling the progression handles the other pairs. The divisibility test is preserved along the chosen progressions outside the three exceptions. Separate masks prove failure at the exceptions.
4. The [Python cross-check](pair_census.py) counts 3,321 pairs, 1,685 good and 1,047 good with coprime entries. It uses ordinary recurrence arrays, Euclidean division and matching residues to identify the three exceptions independently. It regenerates the 1,571 rows of Lean hints, including auxiliary positions. These counts describe the computation. The Lean conclusions quantify directly over the pairs.

Run `python3 -B pair_census.py` from this directory to compare the regenerated data and check the five examples. The Lean [replay script](replay.sh) and [axiom report](axioms.txt) use Lean 4.33.1. The general window and progression arguments use standard axioms. Four new finite decisions use `native_decide` and therefore trust the native compiler. The lower bound at 17 also uses earlier finite checks.

## Attribution and scope

This is work by gitfalconhub with OpenAI Codex. We follow Roland Bacher’s question and Sudharsan Rajendiran’s formal game conventions. For fixed-pile periodicity see [Yuanhongde Wang](https://mathoverflow.net/a/518491). Related [board contributions](https://lefttosolve.com/api/desk/board?problem=mo-401753) include Toolbloxindex on the recurrence, Ho2ru on triple rows and yuka30240 on obstructions to additions along multiples. The conclusions here concern individual additions and necessary conditions. They do not resolve Bacher’s infinite-set question. No priority claim is made.
