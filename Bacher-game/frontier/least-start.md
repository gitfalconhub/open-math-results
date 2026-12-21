# The smallest odd start for two doubled pairs

For odd positive integers $p<q$, consider the four numbers $p,2p,q,2q$. Require all 15 nonempty subsets to be P in [Bacher’s game](https://mathoverflow.net/questions/401753).

**The smallest possible $p$ is 17.** The set $\{17,34,79,158\}$ attains this bound. The larger start $q$ is unrestricted in the proof of the lower bound.

## Reduction to 128 exclusions

If the four numbers work, then $q$ and $2q$ each pass the entire test for individual additions to $\{p,2p\}$. Write $x$ for the remainder of $q$ modulo $4p$. It is odd and positive. The [period theorem](doubled-period.md) shows that $x$ and $2x$ must both pass the same tests.

For odd $p<17$ there are just $2p$ possible odd residues $0<x<4p$. The sum over $p=1,3,5,7,9,11,13,15$ is 128. In each case one of the six required pairs or triples has a legal move to a proved P position. By periodicity the exclusion therefore covers every possible larger start, however large.

## Verification

[StartReduction.lean](StartReduction.lean) verifies the reduction and how a single move rules out a residue. [LeastOddStart.lean](LeastOddStart.lean) includes the 128 exclusions and a direct strategy proof for the 15 subsets of the attaining example. It proves `BCert.LeastStart.least_odd_start` with the exact `BCert.Good` predicate. It uses [the same local strategy verifier](Strategy.lean) as the other doubled-pair example.

[Anchor.lean](Anchor.lean) formalizes Ho2ru’s rules A and B from [Left to Solve board note #2625693](https://lefttosolve.com/api/desk/board?problem=mo-401753). In any multiset containing 1 with every entry odd, the position is P exactly when its length is odd. Adding an even pile larger than all those entries to such an odd-length position also gives P. The proof permits repeated numbers and applies at all lengths. It shortens the finite strategy certificates.

Both the search and the code generator are untrusted. Lean verifies all position proofs using kernel evaluation and the standard axioms. For optional regeneration in this directory, use C++17 and Python 3.9 or later.

```sh
build=$(mktemp -d)
c++ -std=c++17 -O2 least_search.cpp -o "$build/least-search"
"$build/least-search" > "$build/positions.txt"
python3 -B make_least.py < "$build/positions.txt" > "$build/LeastOddStart.lean"
cmp LeastOddStart.lean "$build/LeastOddStart.lean"
```
