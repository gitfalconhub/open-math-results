# A longer period for the pair {3,18}

In [Bacher's game](https://mathoverflow.net/questions/401753), a position is P if the player to move loses. A **fresh addition** is a positive integer z outside {3,18} for which every nonempty subset of {3,18,z} is P.

**The triple P(3,18,z) and the fresh-addition test both have least eventual period 144.** The period works from z = 78 for the triple and from z = 60 for fresh additions. These starting points are exact. In particular, the proposed general period 4ep for {p,ep} already fails at p = 3 and e = 6, where it would be 72.

For every k ≥ 0, both 89+144k and 161+144k pass the two pair tests against 3 and 18. The former triple is winning for the next player and the latter is losing.

## Exact formula

Accept positive z if its residue modulo 144 is in

    0 10 17 23 24 30 36 46 59 60 65 66 72 82 96 102 108 118 132 138

Reverse that answer at the four inputs 17, 23, 29 and 59. Thus 29 works and the other three are excluded. The test concerns one additional integer. Whether several additions can occur together is a different question.

## Lean verification

The declarations below have only the usual axioms `propext`, `Classical.choice` and `Quot.sound` among their dependencies. The finite checks in this package use `decide +kernel`. Imported sibling modules include separate compiler-evaluated results, none of which enter these theorems. See [the axiom reports](axioms.txt).

* [SixBits.lean](SixBits.lean) contains compact bit masks produced by [packbits.py](packbits.py). The data are untrusted.
* [SixSmall.lean](SixSmall.lean) replays the game on sorted positive tuples with largest entry at most 18, using the actual multiset move definition. A vacant slot is represented by zero before the list is formed. For triples only a smallest entry at most 3 is needed.
* [SixRows.lean](SixRows.lean) verifies the fixed cores ∅, {3}, {18} and {3,3j} for 1 ≤ j ≤ 6, allowing a repeated 3. For z > 18 every option either fixes z and changes the core or subtracts a core member from z. The checker verifies the recurrence through 240. Each proposed bit mask repeats after 144 from 79 onward. At z ≥ 241 every subtraction still reaches this periodic region after reducing the argument by 144. Induction on the pile sum then proves the checked bits equal genuine outcomes for all positive z.
* [SixPeriod.lean](SixPeriod.lean) tests each nonzero residue shift modulo 144 for a disagreement and checks the first valid threshold.
* [SixQuery.lean](SixQuery.lean) connects these calculations to the multiset outcome and the full finite-subset predicate. In namespace `BCert.Six`, `triple_period` and `fresh_period` characterize every eventual period m by 144 dividing m. The exact first thresholds are `triple_start` and `fresh_start`.
* [SixExact.lean](SixExact.lean) gives `explicit_fresh` for the residue formula and `counterexample` for the two progressions above.

## Replay

Use Lean 4.33.1 with [the project Mathlib pin](../next/README.md#replay). From that Mathlib project run the following command.

```sh
lake env sh /path/to/open-math-results/Bacher-game/triple36/replay.sh
```

Optional regeneration of the bit masks uses `python3 -B packbits.py` in this directory. A distinct recurrence check runs with `python3 -B verify46.py`. It separates z = r+3n for r = 1,2,3. For each residue, write Yⱼ(n) for P(3,3j,z) and Y₀(n) for P(3,z). For n ≥ j ≥ 1,

    Yⱼ(n) = NOR(Yⱼ₋₁(n), Yⱼ(n−1), Yⱼ(n−j)).

The script obtains the initial bits from direct play. It finds matching length-six windows in all six rows starting at n = 26 and n = 74, enough to propagate the equality forever. The pair bits against 3 and 18 also repeat after 48 steps by forced subtraction. See the [output](checks.txt).

The fixed-core periodicity argument builds on [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang](https://mathoverflow.net/a/518491). The game definitions follow the catalogue statement credited to Sudharsan Rajendiran. Work by gitfalconhub using OpenAI Codex. This finite-seed classification leaves Bacher's infinite-set problem open.
