# Two doubled pairs really can coexist

The set $\{19,38,73,146\}$ is P on **all 15 nonempty subsets** in [Bacher’s game](https://mathoverflow.net/questions/401753). Its odd starts 19 and 73 show that the two-block upper bound is sharp even with the three-pile and four-pile tests imposed. This settles the maximum number of doubled pairs at a fixed power of two. Bacher’s infinite-set problem remains open.

## Direct strategy proof

A position is P if the second player can answer every possible opening move by reaching another position already known to be P. A singleton satisfies the rule vacuously.

[Strategy.lean](Strategy.lean) proves this rule using the earlier `WordMoves` equivalence with the multiset game. It verifies a chosen reply for every move and allows reordering after the reply. It also proves how the list of certified roots establishes `BCert.Good`, the predicate that quantifies over every legal outcome relation and every nonempty finite subset of the stated set.

[SharpDouble.lean](SharpDouble.lean) applies the rule to 2,056 positions in dependency order. For positions with two, three or four piles, each base-six digit in the displayed natural number selects one reply to the corresponding opening move. Zero is the first choice. Lean checks the moves and the resulting positions by kernel evaluation. The proof concludes by checking every nonempty subset as a root.

The final theorem `BCert.Strategy.doubled_good` has only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. Neither the search program nor a compiler-backed evaluation supplies an axiom for this theorem.

## Optional regeneration

The [C++17 generator](sharp_double.cpp) searches a sorted box of positions. It chooses one reply per winning position by a tree-size heuristic, then traces the losing positions needed by the 15 roots. The [Python generator](make_strategy.py) writes the Lean proof. Both programs are untrusted.

Run in the directory containing these files with a C++17 compiler and Python 3.9 or later.

```sh
build=$(mktemp -d)
c++ -std=c++17 -O2 sharp_double.cpp -o "$build/sharp-double"
"$build/sharp-double" > "$build/positions.txt"
python3 -B make_strategy.py < "$build/positions.txt" > "$build/SharpDouble.lean"
cmp SharpDouble.lean "$build/SharpDouble.lean"
```
