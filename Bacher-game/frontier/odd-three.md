# A finite criterion for the odd row with anchor three

Write $P(a,x,n)$ for a losing triple in [Bacher’s game](https://mathoverflow.net/questions/401753). Choose $b=7,13,19,\ldots$ and set $d=b-3$, $S=b+3$. Use the three rows

$$
U(n)=P(3,b-6,n),\quad W(n)=P(3,d,n),\quad V(n)=P(3,b,n).
$$

Suppose $J\ge d$ and $U(n)$ holds exactly on odd inputs for $n>J$. Put $K=\max(0,J-S)$.

**Theorem.** Above $J$, the row $W$ vanishes on odd inputs and toggles on even inputs under shift $d$. There are arbitrarily large even $r$ with $W(r)=W(r+2)=1$. Exactly one of the following alternatives holds.

* If some odd $n$ in $K<n\le K+2b$ has $V(n)=1$, the row $V$ eventually agrees with odd parity.
* Otherwise $V(n)=1$ exactly when $n$ is even and $W(n)=0$, for every $n>J+b$.

[OddThree.lean](OddThree.lean) proves this as `BCert.OddRow.three`. The remaining issue for the proposed induction is to guarantee the hit in every such window. No joint extension claim follows from the triple test.

For the first row $b=7$ the [general odd-anchor theorem](odd-anchors.md) supplies unconditional parity. For the higher rows see also the [paired-miss test](symmetric.md) and [directional path reduction](two-fronts.md).

## Why the mask has both orientations

Here is the general result from [OddAdjacent.lean](OddAdjacent.lean). Let $a$ be odd and $d>2a$ even, suppose the pair $(a,d)$ loses, and put $c=d-a$, $U=P(a,c,\cdot)$, $W=P(a,d,\cdot)$. If there are only finitely many odd $W$-hits, arbitrarily large adjacent even inputs both give hits.

Let $t$ be the larger of $a$ and the last odd hit, taking $t=a$ if there are none. For every even $e>t+c$, $U(e)=0$. Otherwise $W(e)=0$ by the fixed-heap move, $U(e+a)=0$ by subtraction, and $W(e+a-d)=0$ since $e+a-d>t$ is odd. This forces the impossible hit $W(e+a)=1$. Thus

$$
W(r+d)=1-W(r)\qquad(r>t-a,\ r\text{ even}).
$$

If there were no adjacent hits sufficiently far out, there could be no adjacent misses either, by adding $d$. So $W$ on even inputs would alternate under shift two, requiring $d\equiv2\pmod4$. The $d$-toggle transports this rule back to every even $r>t-a$.

**A last odd hit above $a$.** In this case $W(t-a)=W(t+a)=0$ by subtraction. Put $e=t+c$. The equality $c\equiv a\pmod4$ gives $W(e)=0$. Both $W(e-a)$ and $W(e-d)$ vanish, the former by maximality of $t$ and the latter because $e-d=t-a$. The recurrence therefore forces $U(e)=1$. This excludes $U(e+c)$, while $W(e+c)=W(e+c-d)=0$ by maximality of $t$. Hence $W(e+c-a)=1$, contrary to $W(e)=0$ since $4\mid(c-a)$.

**No odd hit above $a$.** The repeated heap at $W(d)$ allows a move to the losing pair, so $W(d)=0$. Strict alternation now gives $W(2a)=0$ and $W(d-2a)=1$. The pair $(a,d-2a)$ loses after two pair flips. By the earlier `DoublePeriod.triple_shift` identity, $W(2a)=0$ forces $P(a,2a,d-2a)=1$. Subtracting $d-2a$ from $d$ then contradicts $W(d-2a)=1$.

For the original three rows, the pair $(3,d)$ loses because $d\equiv4\pmod6$ and $(3,4)$ loses. Above $J$ the internal move into $U$ blocks all odd $W$ inputs, so at even $r>J$ the recurrence gives $W(r+d)=1-W(r)$. For $d=4$ alone this toggle already rules out strict alternation. For $d\ge10$ apply the general result.

## Propagating one hit

If $V(x)=1$ for odd $x>J$, it excludes hits at $x+3$ and $x+b$. Thus $V(x+S)=1$ since $W(x+S)=0$. Also $V(x+2b)=1$ whenever $W(x+2b-3)=1$. One may first advance by a multiple of $S$ to achieve this extra condition. Indeed $W$ on even inputs above $J$ repeats by $2d$, the gcd of $S$ and $2d$ divides four, and the pair of adjacent even hits represents both even residues modulo four. The Chinese remainder theorem aligns the progressions.

Repeating the extra step reaches every odd residue modulo $S$, because $\gcd(2b,S)=2$. The ordinary $S$ step fills the rest of each progression. This excludes all sufficiently large even inputs by subtraction of three.

## Why a finite window suffices

For any odd $a<b$ and any $K\ge0$, let $x$ be the first odd $P(a,b,x)$ hit after $K$. If $x>K+2b$, both $x-a$ and $x-b$ are misses and their two odd predecessors lie strictly between $K$ and $x$. Thus both $P(a,b-a,x-a)$ and $P(a,b-a,x-b)$ hold, impossible since these inputs differ by $b-a$. This proves the $2b$ window bound without a lower-row hypothesis.

With anchor three, an odd hit above $K$ gives one above $J$ after adding $S$ because the new mask is already zero. In the absence of such a hit, both odd predecessors of any even $n>J+b$ are misses, giving the second alternative directly.

## Prior work and verification

The recurrence is the three-heap specialization of fixed-seed periodicity work by [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and [Yuanhongde Wang](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm). On the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), Ho2ru’s notes 2625653 and 2625740 study general three-heap periods. The sum step, extra step and residue propagation follow yuka30240’s note 2764544, where the desired parity is even. Here the desired parity is odd, and the last-hit argument removes the separate requirement to rule out strict alternation. The anchor-three pattern was suggested during an Antigravity desktop review. No priority claim is made.

Compile against the project’s `RayGame`, `DoublePeriod` and `Reflect` dependencies and their prerequisites with Lean 4.33.1. With these modules and the local output directory on `LEAN_PATH`, run

~~~sh
for m in OddToggle OddAdjacent OddSteps OddMiddle OddWindow OddAdvance OddThree
do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
~~~

The [axiom report](axioms.txt) for these theorems records only `propext`, `Classical.choice` and `Quot.sound`. The proof uses no empirical bound on the size of $b$.
