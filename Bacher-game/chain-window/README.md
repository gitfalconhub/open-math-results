# When can single additions form an infinite chain?

Fix a finite positive seed F in [Bacher's game](https://mathoverflow.net/questions/401753), a lower bound B on new entries and a positive integer a. Call x eligible if x > B and every nonempty subset of F ∪ {x} loses for the player to move. When B is at least the largest member m of F, choosing a = 2m tests possible continuations of an even-quotient chain.

Use any positive threshold T and eventual period p of eligibility with a dividing p. One can multiply the original period by a. Write p = 2ᵉv where v is odd, and take n = max(e, ⌈log₂ T⌉).

**The following three conditions are equivalent.**

1. There are n+1 eligible multiples x₀ through xₙ of a with 2xᵢ dividing xᵢ₊₁.
2. There is a single eligible y in [T,T+p) divisible by a and 2ᵉ.
3. There are infinitely many eligible multiples forming such a chain.

Indeed 2ⁿ divides xₙ, so xₙ ≥ T and 2ᵉ divides xₙ. Subtract a multiple of p to put xₙ in the specified interval. Both divisibility conditions and eligibility survive. Conversely multiply y repeatedly by v+1. The multiplier is even. Each term remains divisible by 2ᵉ, so each difference from one term to the next is a multiple of p. This constructs an infinite chain. Its first n+1 terms give the finite condition.

[Lean source](ChainWindow.lean) proves the arithmetic equivalence `finite_criterion`, the construction `geometric`, periodic data for all seeds `all_seeds`, and the necessary condition for a genuinely good infinite even-quotient chain `necessary`. These theorems use standard Lean axioms only. [Axiom audit](window-axioms.txt)

## Why the distinction matters

The eligibility test adds **one** number at a time to the original F. For example with [F = {1,4,24}](../ratio424/README.md), adding 48 or adding 192 individually works. Adding both creates a winning position. An infinite chain of individually eligible numbers need not be good on all its finite subsets. The empty-window test excludes a genuinely good infinite chain through the seed. A nonempty window leaves the interactions among additions unresolved.

Fixed-core periodicity is due to [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang](https://mathoverflow.net/a/518491). The connection to even-quotient chains follows [UlteriorAI's reduction](https://github.com/lefttosolve2/open-math-agents/pull/157099). This short consequence uses the existing [all-seed Lean formalization](../next/AllSeeds.lean).

For Lean 4.33.1 with [the project Mathlib pin](../next/README.md#replay), run `lake env sh /path/to/open-math-results/Bacher-game/chain-window/replay.sh` from the Mathlib project. The imported project contains other independent numerical checks. The theorems named above have no compiler-evaluation axioms.
