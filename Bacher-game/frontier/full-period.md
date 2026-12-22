# When the full least common multiple is forced

Consider a finite set $S$ of positive piles in [Bacher’s game](https://mathoverflow.net/questions/401753). A fresh positive integer succeeds if every nonempty subset after adding it is a loss for the player to move. Assume there are infinitely many such individual choices. Let $p$ be an eventual period of their indicator and $D$ the least common multiple of $2a$ over $a\in S$.

The [general divisibility result](factor.md) gives $D\mid3p$. Here is a condition that forces $D\mid p$ even when the starting set contains multiples of three.

**Suppose $d\,3^j$ is a starting pile with $1\le d\le4$, and no starting pile is divisible by $3^{j+1}$. Then $D\mid p$.** There is no restriction on the number of other piles. This says every eventual period must be a multiple of $D$. It does not say that $D$ itself works.

For instance, if 18 is present and no starting pile is a multiple of 27, the conclusion applies. See [ThirdSet.lean](ThirdSet.lean), theorem `full_lcm`.

## A restriction on every late success

Suppose $2a\nmid p$ at a starting pile $a$. Then $a=3w$, and for **every** successful $x$ in the periodic part, the integer

$$s=\frac{w}{\gcd(x,w)}$$

satisfies $s\ge5$ and $3\nmid s$. Every power of three dividing $a$ must divide $3x$. For example, if $27\mid a$, the exception forces all sufficiently large successful $x$ to be multiples of 9.

To see this, the earlier progression lemma gives $2a\mid3p$. The missing factor therefore implies $\gcd(p,2a)=2w$. The progression starting at $x$ forces the pair with $a$ to pass on the entire residue class of $x$ modulo $2w$. Remove the common scale $k=\gcd(x,w)$, so the normalized first pile is $3s$ and the normalized class is $t=x/k$ modulo $2s$.

* If $3\mid s$, translate by $3s$ when necessary to make the class odd. Translation reverses all outcomes, so constancy is preserved. Take the inverse $r$ of the odd class modulo $2s$, between 1 and $2s-1$. Both $r$ and $r+4s$ are units modulo $6s$, since every prime factor of $6s$ divides $2s$. They lie in opposite halves. Inverting them yields members of the class with opposite pair outcomes by the [sign lemma](LiftHalf.lean).
* For $1\le s\le4$, each residue class modulo $2s$ has a failing pair among the first $6s$ positive numbers. The short subtraction check in [ThirdCore](ThirdCore.lean) uses ordinary kernel reduction.

Thus $s$ is coprime to three and divides $a$. If $a=d\,3^j$ with $d\le4$, this would imply $s\mid d$, which is impossible. Therefore $2a\mid p$ for such a pile. When $3^j$ is maximal in the set, this also supplies every missing power of three for every other pile.

The lower bound five is exact for **one progression of pair successes**. The pile 15 passes with every $6+10k$, giving $w=5$ and $s=5$. This is not an example of a shortened period for the full indicator.

## Consequence for the two residue classes

For the [two-pile family](rays.md) with $2\le a<b$, $a$ even, $b\equiv\pm1\pmod a$, a good pair and infinitely many additions, the least period is exactly $2ab$ whenever $a=2\cdot3^j$ or $a=4\cdot3^j$. This includes 6, 12, 18 and 36 as the smaller pile. Apply `small_cofactor` in [ThirdExample](ThirdExample.lean) with `ray_of` in [RayBridge](RayBridge.lean). The earlier conclusion for $3\nmid a$ still holds.

## Separate computational check for starting pairs through 82

[PairHorizon](PairHorizon.lean) proves that every good pair in this range has infinitely many individual choices. An additional **Python check** found that $D$ divides every eventual period for each of these 1,685 good pairs. This extra finite classification has not been formalized in Lean.

For 934 of the pairs, $3\mid D$. The other cases follow immediately from $D\mid3p$. For each of those 934, [third_check.py](third_check.py) finds a residue modulo $D$ supporting arbitrarily large additions, with at least one of its rotations by $D/3$ or $2D/3$ failing a pair test. If $D\nmid p$, repeated shifts by $p$ would have to visit both rotations. To certify an unbounded residue the script works on multiples of the common scale and matches the triple row to both pair tests modulo the greatest common divisor of their periods. Run `python3 -B third_check.py` from this directory.

## Verification and attribution

The five new Lean files use only standard axioms. [ThirdUnit](ThirdUnit.lean) proves the opposite outcomes, [ThirdCore](ThirdCore.lean) handles the small cases, [ThirdAnchor](ThirdAnchor.lean) derives the restriction on progressions, and [ThirdSet](ThirdSet.lean) applies it to the full game. [ThirdExample](ThirdExample.lean) contains the sharp pair example and the application to the two residue classes. See the [audit](axioms.txt) and [replay instructions](README.md).

Work by gitfalconhub with OpenAI Codex. The underlying pair obstruction is due to Ho2ru, [Left to Solve note 2625942](https://lefttosolve.com/api/desk/board?problem=mo-401753). See [the earlier proof and credits](factor.md) for the game conventions, recurrence and period arguments. No priority claim is made. Bacher’s infinite-set question remains unresolved here.
