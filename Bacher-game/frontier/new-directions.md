# Three tests for building larger Bacher sets

These are partial results for [MathOverflow 401753](https://mathoverflow.net/questions/401753). A **good set** passes the losing-position test on every nonempty finite subset. All statements use the same game with repeated piles allowed during play. None settles the infinite-set question.

| Question | Result | What remains open |
| --- | --- | --- |
| Can a good triple always be enlarged by scaling and adjoining 1? | [No.](magnify.md) The good triple $\{6,12,27\}$ admits no positive integer scale. For $\{2,4,9\}$ the only successful scales are 2 and 4. | These triples lie outside the case where each pile divides the next. |
| Can infinitely many numbers be chosen so that any two jointly extend $\{1,2\}$? | [A necessary obstruction to failure.](progression.md) Failure would force the four-pile row to be exactly the complement of the ordinary pair row across entire arithmetic progressions, simultaneously at many scales. It would also force [arbitrarily wide alternating patterns](strips.md) at a fixed spacing. | Proving or excluding that obstruction remains open. Success would still leave the tests on three or more new numbers. |
| How can scaling change the possible periods for one new number? | [A lower bound by divisibility.](scaled-rotations.md) For a good pair $0<m<k$ with $k/\gcd(k,m)\le82$, every eventual period for single additions is divisible by $\operatorname{lcm}(2k,2m)$. | The divisor need not have been shown to be a period. |

## Proof boundaries

* The first result includes all fourteen nonempty proper subsets at every positive even multiplier. The proof uses a single winning move on the full position, then verifies the two small successes by explicit response trees. All these statements use only the standard Lean axioms.
* The second is a conditional theorem about actual game positions. Its proof includes the construction by congruences and the transfer to the original all-subsets condition for two additions. It uses only the standard axioms.
* The rotation criterion and its general tail consequence also use only the standard axioms. The numerical period result additionally uses a single compiler-backed evaluation in [RotationData.lean](RotationData.lean) to verify finite witnesses. The [audit](rotation-audit.txt) identifies it. The arithmetic cross-check is separate.

## Reproducing the checks

Use [Lean 4.33.1 and the pinned Mathlib](../next/README.md#replay). The [complete build script](replay.sh) runs one Lean job at a time. From the Mathlib project, run the following command with the path to this checkout.

```sh
lake env sh /path/to/open-math-results/Bacher-game/frontier/replay.sh
```

The new modules follow the earlier frontier modules in that script. The final statements and axiom reports are in [MagnifyResult](MagnifyResult.lean), [Progression](Progression.lean), [InfiniteProducts](InfiniteProducts.lean), [AlternatingStrip](AlternatingStrip.lean) and [RotationAudit](RotationAudit.lean). See the [captured proof reports](construction-audit.txt) and [rotation reports](rotation-audit.txt).

Run these optional Python 3.9+ checks from this directory with assertions enabled.

```sh
python3 -B magnify_check.py
python3 -B magnify_small.py | cmp - MagnifySmall.lean
python3 -B scale_check.py
```

The literal checker plays each legal subtraction at scales 1 through 20. The generator regenerates the three response certificates. The last program uses the existing triple recurrence to recheck the 1,047 primitive pairs and their coverage of 1,685 good pairs with larger pile at most 82. [Expected check output](construction-checks.txt) · [Two independent four-heap calculations](strips.md#finite-checks)

Work by gitfalconhub with OpenAI Codex. Gemini in the Antigravity app contributed exploratory checks on the public game. The proofs and independent tests here determine the scope of each claim. The base sources are [commit 4d050d3](https://github.com/gitfalconhub/open-math-results/tree/4d050d3906230cc3681fde3290a870773c888447/Bacher-game/frontier). Each proof note credits earlier work. There is no claim of priority or of a platform award.
