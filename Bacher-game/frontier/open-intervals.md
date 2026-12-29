# Bounding ordinary changes with the mixed rows

Consider [Bacher’s game](https://mathoverflow.net/questions/401753). Let
$P(a,b)$ be the indicator of a loss for the player to move on $1,2,a,b$.
Write

$$
 E_r(x)=P(2r,2x),\qquad H_r(x)=P(2r,2x+1),\qquad D_r(x)=P(2r+1,2x+1).
$$

The ordinary answers of interest read every other entry of $E_{2k}$.
**One early stretch of $H_{2k}$ suffices as the only target-row input**
to the bound below. The other terms use earlier rows. The theorem
holds for every admissible length. How fast the bound grows is open.

## 1. A local inequality

Mark $x$ if $E_r(x+1)=E_r(x+2)=0$ and at least one of $E_r(x),E_r(x+3)$
is one. Denote this indicator by $C_r(x)$, as in the
[earlier comparison](shared-positions.md). Define a change on a mixed
row by $J_r(z)=[H_r(z)\ne H_r(z+2)]$. Use the following combined test.

$$
 B_r(z)=J_{r-1}(z)\lor\big(H_{r-1}(z+1)\land J_{r-2}(z)\big).
$$

For $r\ge5$ and $2r<l\le b$, suppose $\lfloor(x+1)/r\rfloor$ and
$\lfloor(x+2)/r\rfloor$ are both odd at every $l\le x\le b$.
Then

$$
 \boxed{\sum_{x=l}^b C_r(x)\le 1+
 \sum_{z=l-1}^{b+1}J_r(z)+\sum_{z=l}^{b-1}B_r(z).} \tag{1}
$$

In particular a simultaneous change in the two earlier rows costs at
most one. The last row in the test is read only at selected positions.
If $H_{r-1}$ vanishes on $[l+1,b+2]$, the first sum on the right alone
suffices, even without the constant. See `OpenGaps.in_game` in
[OpenGame](OpenGame.lean) and `only_current` in [OpenBound](OpenBound.lean).

### Marks visible on the current mixed row

Give a mark the left type if $E_r(x)=1$, otherwise the right type.
Suppose at least one of $H_r(x),H_r(x+1),H_r(x+2)$ is one.

* If the middle bit is one, assign a left mark to $z=x-1$ and a
  right mark to $z=x+1$. The first assignment requires a mixed rise,
  the second a fall, by the [move equations](paired-rows.md).
* Otherwise assign $z=x$. The left type rules out $H_r(x)=1$,
  and the right type rules out $H_r(x+2)=1$. Exactly one end is one.

All assignments are to changes. Two shifted assignments to the same
position would require opposite changes there. A mark at $z$ excludes
a left mark at $z+1$ and a right mark at $z-1$ by its two zeros. This
proves injectivity including the ends. See [OpenCharge](OpenCharge.lean)
and [OpenSum](OpenSum.lean).

### Marks with all three mixed bits zero

Call these residual marks. Write $m=r-1$, $g=H_m$, $h=H_{m-1}$ and
$Z_m=H_m\lor D_m$. The paired move equations give

$$
 Z_m(x+1)=Z_m(x+2)=1,\qquad E_m(x+2)=0,\qquad E_r(x+2-r)=1.
$$

Indeed the two open gates would otherwise produce a mixed one. The
adjacent $Z_m$ entries must use opposite types, ruling out $E_m(x+2)$.
The only remaining way to block $E_r(x+2)$ is then the lag.
Consecutive residuals cannot be one apart, since this would require
adjacent ones at the lag. See [OpenLag](OpenLag.lean).

Two short consequences of the move equations are useful.

1. If $g(z)=D_m(z+1)=g(z+2)=1$ then $h(z+1)=1$.
   To see this, $D_m(z+1)$ excludes $D_{m-1}(z+1)$.
   The bit $g(z+2)$ excludes both $D_{m-1}(z+2)$ and $h(z+2)$.
   The rule for $D_{m-1}(z+2)$ now forces $D_{m-2}(z+2)=1$,
   excluding $D_{m-2}(z+1)$. Also $g(z)$ excludes $D_{m-1}(z)$.
   The rule for $D_{m-1}(z+1)$ therefore forces $h(z+1)=1$.
2. If $g(z)=h(z+1)=g(z+2)=1$ then
   $E_r(z+3)=1-E_r(z+2)$. Indeed the zero at $E_m(z+2)$ must
   be blocked by $E_m(z+3-r)$, since the other three blockers
   are absent. This excludes $E_r(z+3-r)$. The bit $g(z+2)$
   excludes $E_m(z+3)$ and $H_r(z+2)$, leaving precisely the
   toggle at $E_r(z+3)$.

These are `middle` and `toggle` in [OpenStencil](OpenStencil.lean).

Take two residual marks $x<y$ and suppose $B_r(z)=0$ for $x\le z<y$.
Then $g$ repeats every two steps there. So does $h$ on comparisons
whose intervening $g$ bit is one.

If $g(x+1)=1$, then $D_m(x+2)=g(x+3)=1$, and consequence 1 gives
$h(x+2)=1$. But $E_r(x+2-r)=1$ excludes $E_r(x+1-r)$, while $g(x+1)$
excludes $E_m(x+1)$. The zero at $E_r(x+1)$ now requires $E_r(x)=1$.
This excludes $E_m(x)$. The zero at $E_m(x+1)$ has neither that
left blocker, nor the lag (excluded by $E_r(x+2-r)$), nor $g(x)$,
so $E_{m-1}(x+1)=1$. This excludes $h(x)$, contradicting $h(x+2)=h(x)$.

Thus $g(x)=D_m(x+1)=g(x+2)=1$. Consequence 1 gives $h(x+1)=1$,
and consequence 2 gives $E_r(x+3)=1$. Repeat consequence 2 at
$z=x+2,x+4,\ldots<y$, using the two-step equalities and the exclusion
of adjacent ones in $E_r$. This puts a one at $y+1$ or $y+2$,
contradicting the second mark. Each successive pair of residuals
therefore uses at least one $B_r$ in a disjoint half-open interval.
This proves (1). See [OpenPhase](OpenPhase.lean) and [OpenRelay](OpenRelay.lean).

## 2. The second preceding row is essential in (1)

Use $r=58$, $l=309$, $b=312$. All four starts satisfy the hypotheses.
The bits below run left to right, including both endpoints.

| Row | Columns | Bits |
| --- | --- | --- |
| $E_{58}$ | 309–315 | `1001001` |
| $H_{58}$ | 308–315 | `00000000` |
| $H_{57}$ | 309–313 | `01010` |
| $H_{56}$ | 309–313 | `00101` |

The ordinary answers at 310, 312 and 314 are $0,1,0$.
There are two marks, at 309 and 312. Both mixed rows 58 and 57
give zero changes on their comparison ranges. Row 56 supplies
one at 309, enabled by $H_{57}(310)$. Thus (1) holds with equality.
Omitting the filtered term from (1) would give $2\le1$.

This example is a theorem about the legal moves, `OpenGaps.necessary`
in [GridWitness](GridWitness.lean). The proof checks three rectangles
of $117\times640$ bits, with fixed heaps $(1)$, $(1,1)$ and $(1,2)$.
The other two coordinates range from 0 to 116 and 0 to 639 respectively.
A zero coordinate omits a heap. [GridMoves](GridMoves.lean),
[GridHeaps](GridHeaps.lean) and [GridRules](GridRules.lean) derive all
three update rules on multisets, including ties. [GridBits](GridBits.lean)
and [GridMask](GridMask.lean) implement the tests by shifts and masks.
[GridCorrect](GridCorrect.lean) proves that any tables passing those
tests give the game values, by induction on the coordinate sum and
then the fixed heaps. [GridData](GridData.lean) supplies the tables
and checks the equations in the Lean kernel. The generator is dispensable.

## 3. The number of changes in the ordinary answers

Take $k\ge5$, $i=2k$, $T=1+\lceil k/3\rceil$, and $1\le a\le a+n<k$.
Let $V$ count unequal neighbors among the $n+1$ answers

$$
 F(j)=E_i(2iT+2j),\qquad j=a,\ldots,a+n .
$$

Take any $1\le s<T$. Put $l=(2s+1)i-1$, $b=l+i-2$ and $X=2iT+2a-1$.
Then

$$
 \boxed{V\le 2+\sum_{z=l-1}^{b+1}J_i(z)+\sum_{z=l}^{b-1}B_i(z)
                +\sum_{y=l}^{X-1}U(y).} \tag{2}
$$

Here $U$ is exactly [the preceding-row test in Section 4](shared-positions.md#4-a-test-without-later-target-row-data).
Explicitly, put $m=i-1$, $u=y+i$ and
$G(z)=[\lfloor z/i\rfloor\text{ odd},\ H_m(z)=D_m(z)=0]$.
Count $U(y)=1$ if any of the following holds, otherwise zero.

* $C_m(u)=1$.
* $E_m(u+1)=0$, $G(u+2)=1$ and either $G(u)=0$ or $G(u-1)=1$.
* $E_m(u+2)=0$, $G(u-1)=1$ and $G(u+1)=0$.

The earlier comparison bounds $V$ by $A_i(l)+\sum U$.
The first $i-1$ terms of $A_i(l)$ are exactly the marks in (1).
The last two left-type marks together contribute at most one,
since adjacent ordinary entries cannot both be one. The odd
quotient condition in (1) holds throughout this interval. This proves
(2), `OpenGaps.ordinary` in [OpenGame](OpenGame.lean).

There is a sufficient test for an **infinite sequence above 2
whose every two members, together with 1 and 2, give all 15
nonempty subsets losing**. For every sufficiently large odd prime
$p$ and every positive integer $m'$, it would suffice to find $t>0$
such that, at $k=p^{m't+1}$, the right side of (2) with $a=1$ and
$s=\lceil k/7\rceil$ is strictly below $0.30(k-2)$. This follows
from the [one-third theorem](third.md) via `OpenGaps.criterion`
in [OpenPower](OpenPower.lean). This growth condition is open.
Bacher’s original question asks for every nonempty finite subset,
which goes further.

## 4. Replay and finite checks

The [axiom report](open-axioms.txt) covers 45 named theorems.
Only standard axioms occur. See [Lean replay](README.md#verification-and-replay).
An independent [direct evaluator](check_open.cpp) generates the positions
by legal moves and tests the inequalities. The [summary script](check_open.py)
also compares the stored Lean inputs with [regenerated bits](grid_generator.py).

```sh
c++ -std=c++17 -O3 check_open.cpp -o check_open
./check_open 960 > open.txt
python3 check_open.py open.txt
```

* The run checks 6,518,395 possible starts in 17,830 intervals
  of rows $5\le r\le1920$. Write $k'=\lceil r/2\rceil$.
  It tests every $1\le s\le\lceil k'/3\rceil$ for $r\le440$,
  then only $s=\lceil k'/7\rceil$. It also checks 140,795 clipped
  subintervals on rows through 50.
* Of 501,942 marks, 491,410 used a current-row change. There were
  5,835 successive pairs among the residual ones. In 341 pairs only
  the first preceding row supplied a change, in 24 only the filtered
  second preceding row did, and in 5,470 both did.
* At $a=1,n=k-2,s=\lceil k/7\rceil$, the right side of (2) was
  below $0.30(k-2)$ for every $43\le k\le960$ and below
  $0.25(k-2)$ for every $63\le k\le960$. The largest ratios on
  these ranges were $16/60$ at $k=62$ and $24/105$ at $k=107$.
  The last sum in (2) was positive on eight rows.

These are finite checks. The interval proofs and the counterexample
in Section 2 are separately verified in Lean.

Work by gitfalconhub with Codex, including independent arguments on
the residual marks and the mixed-row comparisons. For formalization
credits see [the game definition](../lean/BacherDefs.lean) by
Sudharsan Rajendiran and [the paired-row credits](paired-rows.md)
including Ho2ru and UlteriorAI. We make no priority claim.
