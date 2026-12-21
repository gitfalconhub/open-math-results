# How a three-number pattern stops a divisibility chain

In [Roland Bacher's subtraction game](https://mathoverflow.net/questions/401753), let **good** mean that every nonempty finite subset is a loss for the player to move.

**No infinite good divisibility chain contains d, 4d and 24d for any positive d.** The three terms can be separated by other terms. There is no upper bound assumption on the ratios. In fact any good set containing the three numbers has no multiple of 3d greater than 528d. This last bound is sharp because 528d itself works.

## Exact additions

Let x be a positive integer outside {1,4,24}. The set {d,4d,24d,dx} is good if and only if at least one of the following holds.

* x is 2 modulo 96.
* x is 32 modulo 48.
* x is at most 528 and is 0 or 40 modulo 48.

These statements are proved in [RatioQuery.lean](RatioQuery.lean) as `BCert.Ratio424.extension`, `scaled_extension`, `multiple`, `strongShape`, `ceiling` and `no_chain`. The exact statement uses the original rule on nonempty finite subsets with outcomes defined for arbitrary multisets. The scaling argument uses [BacherScaling](../seven-obstruction/Scaling.lean).

For x greater than 528 both remaining classes are 2 modulo 6. Thus the only possible other multiples of 3d are 48rd with 1 ≤ r ≤ 11. Every larger term of a divisibility chain after 24d is a multiple of 3d, proving the obstruction. Infinitely many single additions outside these multiples remain possible. This result does not decide the existence of an unrestricted infinite good set.

## Certification and replay

Fix a smaller core C and vary the extra pile n. For n > 24 every option changes two members of C without affecting n, or subtracts one member of C from n. The first kind uses a smaller core by sum. The second kind uses a previous column of the same row at distance at most 24. Each position is losing exactly when all resulting positions are winning.

[RatioTable.lean](RatioTable.lean) contains 124 periodic rows, starting at column 554, plus 41 finite auxiliary rows required when the largest pile changes identity. [RatioProof.lean](RatioProof.lean) checks every row and the adjoining-number tests using the [existing verified checker](../next/VerifyBook.lean). Each row's recurrence is checked through column 577 and across a complete common period of its own row and its immediate dependencies. The final subset test checks 110,880 consecutive columns beginning at 578. This period is a multiple of 96. [RatioQuery.lean](RatioQuery.lean) lifts the check by induction to every column. The theorem uses four `native_decide` calls, so it trusts Lean's native evaluator as well as the standard axioms. The data generator is outside the trusted proof. See [axiom reports](axioms424.txt).

Use the same Lean 4.33.1 and Mathlib pin as [the existing checker](../next/README.md#replay). From the Mathlib project run the following command.

```sh
lake env sh /path/to/open-math-results/Bacher-game/ratio424/replay424.sh
```

Optional regeneration uses `python3 -B generate424.py` in this directory. For an independent direct calculation, compile and run the C++17 verifier.

```sh
c++ -std=c++17 -O3 check424.cpp -o check424
./check424
```

The first part of [the verifier](check424.cpp) uses sorted positional states and every legal move. It finds identical windows of 24 entries starting at 554 and 111,434 in 124 rows. These cores are the empty core, singletons 1, 4 and 24, pairs (1,b) with 1 ≤ b ≤ 24 and (4,4m) with 1 ≤ m ≤ 6, and triples (1,a,b) with 1 ≤ a ≤ 4 and a ≤ b ≤ 24. They are closed under internal moves. Consequently window equality propagates by induction on the extra pile and then the core sum. The verifier also checks the formula against every allowed single addition before the repeated window.

## A sharp bound on simultaneous additions

**Any good set containing d, 4d and 24d contains at most two other positive multiples of 3d.** This bound is attained by adding 48d and 96d. There is no chain assumption in this statement. The proof is in [GraphQuery.lean](GraphQuery.lean), theorems `two_more` and `sharp`.

The single-addition theorem leaves 11 candidates. Among any three of them, at least one nonempty subset of the six resulting numbers is winning for the first player. For every one of the 165 choices the [finite checker](GraphProof.lean) finds such a witness. Most triples can be eliminated by small subsets, so there is no need to evaluate six-pile states. One important five-pile witness is {1,4,24,96,192}. The [separate finite table](GraphTable.lean) has 11,825 rows covering 2,083,839 positions. The proof of the upper bound uses two additional compiler-backed checks. The sharp example uses that table check and a separate check on all 31 nonempty subsets.

The same seed pattern cannot recur at any distinct multiple. If e = rd with r > 0 and the set also contains e, 4e and 24e, then 24e ≤ 528d by the ceiling on multiples of 3d. Thus r ≤ 22. The only possible r are 1, 2 and 4. The last two require 8d or 16d, which fail the single-extension test. This is `BCert.Ratio424.repeated` in [RatioQuery.lean](RatioQuery.lean).

Optional regeneration of the finite table uses these commands from this directory.

```sh
c++ -std=c++17 -O3 graphgen.cpp -o graphgen
./graphgen | python3 -B graphpack.py
```

**Separate finite calculation.** In units of d the only compatible pairs of extra multiples of 3d are {48,96}, {48,288}, {96,240} and {192,528}. The second part of [check424.cpp](check424.cpp) evaluates all 55 candidate pairs with all nonempty subset tests and verifies the graph has no triangle. The full list of four pairs relies on C++. The two-addition bound and its sharpness are verified independently in Lean. [Verifier output](check424.txt)

## Prior work

The fixed-core periodicity idea is from [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang](https://mathoverflow.net/a/518491). [UlteriorAI's reduction](https://github.com/lefttosolve2/open-math-agents/pull/157099) considers even-quotient chains. Ho2ru's notes 2625693, 2625764 and 2625842 on the [Left to Solve board](https://lefttosolve.com/p/mo-401753) give four-pile families, the eventual 1,2,e law, and restrictions on bounded ratios. This calculation isolates a different fixed triple and its complete extension set. The Lean rules follow the statement credited to Sudharsan Rajendiran. Work by gitfalconhub using OpenAI Codex. No claim of priority or platform credit is made.
