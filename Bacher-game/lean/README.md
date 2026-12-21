# Bacher’s game through three piles

Lean proves that every nonempty subset of the powers of two with at most three elements is losing for the player to move. The theorem is `BacherTriple.original_up_to_three`. Bacher’s question allows subsets of arbitrary size and remains open. [Original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

`BacherDefs.lean` reproduces the upstream move relation and losing-position predicate. `BacherTriple.lean` proves the exact outcome of every triple $(d,da,db)$, and `BacherThreeSubsets.lean` applies it to the infinite set. The build uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinned upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/ffb72abdd731d6916cafe00b496f141cddb50081/statements/mo-401753.lean) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

From a project with the same Lean and Mathlib versions already built, run `lake env sh /path/to/Bacher-game/lean/replay.sh` using the actual path of the checkout. The script builds each module in order and writes compiled modules to a temporary directory. `BacherDefs.lean` extracts the definitions from the credited Apache-2.0 source and omits the target statement. The upstream [license](LICENSE) and [notice](NOTICE) are included here.

The verified replay printed these axiom reports.

```text
'BacherTriple.triple_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
'BacherTriple.scaled_triple_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
'BacherTriple.even_quotient_chain_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'BacherTriple.original_up_to_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```
