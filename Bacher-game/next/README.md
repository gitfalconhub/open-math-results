# Exactly one extension of {1, 2, 12, 72}

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), a move subtracts the smaller pile from the larger, deleting one copy at equality. The player with no move loses. Call a set **good** if the player to move loses on every nonempty finite subset.

**96 is the only positive integer outside {1, 2, 12, 72} that can be added while keeping the set good.** In particular, {1, 2, 12, 72, 96} is maximal by inclusion. No infinite good set can contain the initial four numbers. This leaves Bacher’s question about other infinite sets open.

[Lean theorem](UniqueExtension.lean) · [Axiom audit](axioms.txt) · [Reproduction guide](#replay) · [General finite sets](AllSeeds.lean)

On the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), Ho2ru gave four-pile families in note 2625693 and the eventual law for (1,2,e,n) in 2625764. The latter already excludes positive even-multiple continuations at e = 72. The certificate here determines every positive addition to {1,2,12,72}, including 96. LDJAI’s notes 932505 and 934175 give the progression obstruction and density-zero consequence. See also [the later results for general anchors](../frontier/README.md).

## What is verified

| File | Precise scope |
|---|---|
| [WordMoves](WordMoves.lean) | The executable list of moves agrees with the multiset rules, including equal deletion. Every move decreases the sum. |
| [VerifyBook](VerifyBook.lean) | General soundness proof for finite and periodic rows of outcomes. |
| [Table](Table.lean) and [TableProof](TableProof.lean) | Generated data and a Lean check of its local recurrence and periodic transitions. |
| [UniqueExtension](UniqueExtension.lean) | All positive additions, using the full nonempty-subset predicate. The theorems are `BCert.extension`, `BCert.bounded` and `BCert.no_infinite_extension`. |
| [ScaleBlock](ScaleBlock.lean) | The predicate agrees by definition with the imported catalogue rules. For every positive d, the only additional multiple of d allowed alongside d, 2d, 12d, 72d is 96d. No later term divisible by 144d is possible. This does not exclude numbers outside the multiples of d. |
| [Rows](Rows.lean) and [AllSeeds](AllSeeds.lean) | For every finite positive seed, the full test for an added number eventually repeats. An empty period after the threshold forces every good superset to be finite. |
| [Doubles](Doubles.lean) | At most two doubled pairs per power of two. The later [strategy proof](../frontier/sharp-double.md) establishes sharpness under all subset tests. |
| [Consecutive](Consecutive.lean) | For each positive d there is at most one pair of consecutive multiples of d in a good set. Its lower member is the set’s only odd multiple of d. |
| [PairWindow](PairWindow.lean) and [TwoUnits](TwoUnits.lean) | Arithmetic for two piles, exclusion of three-term arithmetic progressions, and invariance under adding two ones when a one is present. |

**Verification boundary.** The specific 96 result is a complete Lean proof using `native_decide`. The axiom audit lists four compiler-backed checks in addition to standard Lean axioms. This trusts Lean’s native evaluation. The generated numbers have no authority on their own. Lean checks a soundness theorem, the table, the exceptional successful set, all smaller failures and the repeating tail. No game outcome or periodicity hypothesis is left for the reader to supply. The general periodicity and consecutive-multiples results have only standard Lean axioms.

## The general method and its limits

For a fixed multiset of smaller piles, changing two of those piles goes to a lower-sum core. Subtracting one of them from the extra large pile needs only finitely many preceding outcomes. After combining the periods of the lower cores, two memory windows at the same phase must agree. Induction propagates that agreement forever. A finite intersection gives the test for all subsets containing the extra number.

This formalizes prior work on fixed-pile periodicity by [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang’s answer](https://mathoverflow.net/a/518491). The theorem proves existence of a period. The threshold may depend on the entire starting set. A nonempty period provides infinitely many possible **individual** additions, with no guarantee that two will work together.

## A restriction independent of the starting set

Suppose every two distinct elements of a set form a losing position. Fix any positive k. There are at most two odd u for which both ku and 2ku belong to the set. There is at most one such u in each odd residue class modulo four. In particular, taking k to be each power of two bounds the number of starts n ≤ X with both n and 2n present by 2(1 + floor(log₂ X)) for X ≥ 1.

Here is the argument behind [Doubles.lean](Doubles.lean). Given distinct odd starts u and v, absorb their common divisor into k. This preserves equality of residues modulo four in both directions since the divisor is odd. With coprime starts, apply the pair criterion three times.

* For u and v, write av = bu + 1 with a even and b odd, 0 < a < u and 0 < b < v.
* For u and 2v, write c(2v) = eu + 1 with c odd and c ≤ u. Comparing inverses modulo u gives 2c = a. The other possible lift a + u is odd.
* For 2u and v, write fv = d(2u) + 1 with d even and d < v. Now 2d = b + v because b is odd.

Thus a is 2 modulo four and b is congruent to −v. If u and v had the same residue then av would be 2 modulo four while bu + 1 would be 0. This contradiction proves the bound.

Lean also checks that {3, 5, 6, 10} passes every pair test, attaining the bound at k = 1. This example only witnesses sharpness for pairs. The [later example 19, 38, 73, 146](../frontier/sharp-double.md) attains the same bound with all 15 nonempty subsets. All three theorems in this file use only standard Lean axioms.

## The certificate and the independent calculation

In the Lean certificate, each row either ends at a finite bound or repeats from 512 onward. For a periodic row the checker handles the initial positions explicitly up to 583. From 584 on it checks every phase over a compatible stride for the row and its children. Every recorded loss must have all options certified wins, and every win must have a certified losing option. The final exclusion checks a block of 144 consecutive additions and proves it repeats.

The separate Python calculation below uses different cutoffs and gives a shorter explanation. The key is to intersect two periods before evaluating five piles.


For the pair (1,x) there are exactly x moves, including deletion at equality. Thus x must be even. Scaling the pair (2,x) down by two shows that x/2 must also be even. Consequently 4 divides x.

For z in {12,72}, let G(z,x) require both (1,z,x) and (1,2,z,x) to be P. Each is a necessary test. The cycle certificate gives the following exact data for multiples of 4.

| z | Starting x | Period | Passing residues |
|---:|---:|---:|---|
| 12 | 19 | 24 | 0 |
| 72 | 410 | 144 | 4, 12, 16, 56, 68, 100 |

No residue in the second row is divisible by 24. Hence **no x at least 410 can pass both tests**. The first row also holds at smaller positive multiples of 4 outside the seed, by direct check. The only remaining simultaneous successes are 96, 120, 240 and 264. Each passes every one of the 30 nonempty proper subset tests. The complete positions give the following results.

| x | Outcome | All winning moves |
|---:|:---:|---|
| 96 | P | None |
| 120 | N | 72 → 71 |
| 240 | N | 72 → 71 or 240 → 238 |
| 264 | N | 264 → 252 |

For 96 the 31 tests include the original seed. The other three numbers fail precisely at the full test. This proves the result.

Scaling gives a restriction on the divisibility-chain approach in [reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/157099). A good chain in which twice each entry divides the next cannot have a further term after d, 2d, 12d, 72d, even when the four are nonconsecutive. Such a term would have to be a multiple of 144d, whereas the only possible multiple of d that can be added is 96d. For general sets the scaled argument constrains other multiples of d only.

## Why the cycle certificate covers infinitely many x

[cycles.py](cycles.py) constructs a table for a fixed multiset C plus a variable pile x. The starting cores are (1,2,a) with 2 ≤ a ≤ 160, together with their internal descendants. Multiplicities matter. The smallest pile 1 remains present. Direct recursive play handles x up to 160. Above 160, either an internal move gives a smaller-sum core D and leaves x fixed, or a move subtracts one core entry from x. Thus a bit is 1 exactly when every corresponding child bit is 0.

Each core has an independently proposed period w and a common threshold T = 4096. The program verifies the following in increasing dependency order.

1. The recurrence holds at every bit from 161 through T + w − 1, including the transition from the exact prefix.
2. Every subtraction distance is at most w. After that first block, all references in the same row are in the periodic region.
3. The proposed repeating bit string satisfies the recurrence on a full common period of the row and all internal children. A cyclic shift implements each subtraction. This checks every possible phase once.

Induction first on the sum of the core, then on x, gives correctness for all x. Each accepted cycle is a verified period and need not be minimal. [unique.py](unique.py) checks the two earlier starting points by direct comparison up to T, then extracts the residue table and resolves the four remaining positions. [labeled.cpp](labeled.cpp) separately plays with permanent pile labels and checks every addition through 553, including a full joint period beginning at 410. This second finite check on its own does not imply the tail result.

## Additional work and its limits

* [Sparsity](sparsity.md) gives a written bound applying to **any** good set, using a theorem from a recent preprint. [PairWindow.lean](PairWindow.lean) proves the two-pile arithmetic and the obstruction to three-term arithmetic progressions directly from the rules. The analytic estimate is external.
* [Four-pile argument](four-piles.md) gives a proposed general quadratic threshold for all positions (1,2,a,b). [Direct finite check](phase.txt) covers row indices 1 through 80. The theorem above uses its own independently certified cycles, so it does not depend on this general argument.
* [TwoUnits.lean](TwoUnits.lean) proves that adding two ones when a one is already present preserves the winner, at every size.
* [Gate](Gate.lean) is the earlier conditional deduction from the two periods. The main Lean theorem goes through VerifyBook and UniqueExtension independently of this file.

## Replay

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) already built. From that Mathlib project, run the following with the absolute path of this checkout.

```sh
lake env sh /path/to/open-math-results/Bacher-game/next/replay.sh
```

The shell script builds all dependencies from this repository in a fresh temporary directory and prints the axiom reports. The three sibling dependencies are the existing game definitions, triple theorem and scaling lemma. [Source for the catalogue definitions](../lean/README.md) · [Axiom output](axioms.txt)

The table is included. Optional regeneration with Python 3.9 or later takes place in this directory using `python3 -B generate.py`. The table is checked by Lean even if it is not regenerated. For independent finite and periodic checks use the following commands in this directory.

```sh
python3 -B cycles.py
python3 -B unique.py
c++ -std=c++17 -O3 labeled.cpp -o labeled
./labeled
c++ -std=c++17 -O3 phase.cpp -o phase
./phase
```

[Cycle outcomes](cycles.txt) · [Unique extension replay](unique.txt) · [Labeled replay](labeled.txt) · [Four-pile checks](phase.txt)

Work by gitfalconhub using OpenAI Codex and independent AI reviews. Gemini was consulted through Antigravity for exploratory ideas. The catalogue conventions are credited to Sudharsan Rajendiran. The earlier [UlteriorAI reduction](https://github.com/lefttosolve2/open-math-agents/pull/157099) gives the triple rule and [sunidhiashtekar’s pair work](https://github.com/lefttosolve2/open-math-agents/pull/223090) uses a determinant criterion. The above results do not claim priority or platform credit.
