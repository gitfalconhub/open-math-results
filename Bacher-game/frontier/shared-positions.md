# Counting changes across several rows of Bacher’s game

For [Bacher’s question](https://mathoverflow.net/questions/401753) consider
the outcomes on heaps $1,2,4k,4q$. When $q$ increases by one, how often
does the outcome change?

The calculation below combines both ways in which a change can come
from an earlier ordinary position. A single position can serve two
requests. Treating those requests as independent can give the wrong
count. A shift of each row by a triangular number puts each competition
on a line. There is an exact expression for the resulting shortage,
including cases where arbitrarily many consecutive rows interact.

The main results are an **identity for a strip of rows** and an **upper
bound using one earlier stretch of the target row and the preceding
row**. The first concerns a different count from the
[diagonal rise estimate](diagonal-count.md). The proof supplies a
sufficient test for an infinite family of compatible pairs. The
asymptotic test and Bacher’s question remain open.

## 1. From the ordinary answers to pairs of zeros

Let $P(a,b)$ mean that the position on $1,2,a,b$ loses for the player to move.
Use the [paired rows and their move equations](paired-rows.md)

$$
 E_r(x)=P(2r,2x),\quad H_r(x)=P(2r,2x+1),\quad D_r(x)=P(2r+1,2x+1).
$$

Throughout, a predicate can also denote its indicator in a sum.
Fix $k\ge5$, $i=2k$, $T=1+\lceil k/3\rceil$. On ordinary
sites $1\le a\le a+n<k$ let $V$ count unequal neighbors in

$$
 F(a),\ldots,F(a+n),\qquad F(s)=E_i(2iT+2s).
$$

The same formula defines $F$ beyond this interval. Write
$X=2iT+2a-1$. Mark a position $x$ in row $r$ if

$$
 C_r(x)=[E_r(x+1)=E_r(x+2)=0,\quad E_r(x)=1\text{ or }E_r(x+3)=1].
$$

Use the left neighbor if present, including when both neighbors
are ones. Denote these marks by $L_r(x)$. The remaining marks are
$R_r(x)$. Define

$$
 A_r(y)=\sum_{x=y}^{y+r-2} C_r(x)+L_r(y+r-1)+L_r(y+r).
$$

Then $V\le A_i(X)$. In fact $A_i(X)$ counts exactly the changes
on **all $k$ edges** starting at $a$, including the extension past
the ordinary interval. At this time all physical odd columns vanish
in $E_i$ by the [phase theorem](earlier-rows.md). For each pair of
successive even columns the mark immediately before them counts a
rise and the mark starting at the first one counts a drop. At the
far end the two extra left tests supply the last drop and a zero.
See [GapComplete](GapComplete.lean) and [GapExact](GapExact.lean).
[GapCompare](GapCompare.lean) proves the upper estimate even without
the phase assumption.

## 2. Moving the cut by one physical column

Set $u=y+r$ and

$$
 J_r(y)=R_r(u-1)+L_r(u+1).
$$

The sum is at most one. The right choice would force $E_r(u+2)=1$,
which excludes the left choice. Direct cancellation gives

$$
 A_r(y+1)+C_r(y)=A_r(y)+J_r(y).                         \tag{1}
$$

For $r\ge3$ and $y>2r$, every $J_r(y)=1$ has at least one of the
following explanations.

* $C_r(y)$ holds in the same row.
* $C_{r-1}(u)$ holds in the preceding row.
* The mixed entries $H_r(u),H_r(u+2)$ read 01, or
  $H_r(u-1),H_r(u+1)$ read 10.

For the left choice, $E_r(u+1)=1$, $E_r(u+2)=E_r(u+3)=0$.
The ordinary rule at $u+3$ requires a one in $E_{r-1}(u+3)$,
$E_r(y+3)$ or $H_r(u+2)$. The one at $u+1$ excludes the corresponding
entries two positions earlier. Ordinary adjacent ones are impossible,
giving the claimed marks. For the right choice, the entries from $u-1$
through $u+2$ read 0001. Apply the rule at $u$. The first zero matters
because a one at $u-1$ could have supplied the obstruction on its own.
See [GapSlide](GapSlide.lean) and [GapArms](GapArms.lean).

## 3. Accounting for shared positions

Choose a bottom row $b$ with $2\le b<i$. Use the rows $b+1$ through
$i$. At a physical cut $x>2i$ in the top row put

$$
 y_r=x+\frac{i(i+1)-r(r+1)}2,\qquad
 S_r=C_r(y_r),\quad Q_r=J_r(y_r),\qquad
 B(x)=\sum_{r=b+1}^{i} A_r(y_r).
$$

Here $y_{r-1}=y_r+r$. Consequently the possible ordinary supplies
for demand $Q_r$ are exactly the two slots $S_{r-1},S_r$ in the
**relaxed counting problem**. The actual move may impose further
conditions on which neighbor is useful. This relaxation suffices for
the identity and the bound.

Process demands in order of increasing $r$. Start with $S_b$ available
if present. Use the preceding supply when available, then the current
one. Pay one extra unit if neither is available. A preceding supply
left over after this step can be discarded. Include any final leftover.
Let $P(x)$ be the number of extra units and $N(x)$ the number discarded.

Equivalently, list the empty slots $S_r=0$ in order. For each successive
pair $l<r$, pay one precisely if all $Q_{l+1},\ldots,Q_r$ are one.
These intervals of demands are disjoint. If $r=l+1$, the mixed
change in Section 2 is compulsory. Otherwise the interval contains
$r-l$ demands competing for $r-l-1$ internal supplies. Its shortage
is one regardless of length. The greedy rule minimizes the number
of extra units for this relaxed problem. The endpoint comparison in
[GapOptimal](GapOptimal.lean) also allows a competing rule to reserve
the last supply. See [GapChain](GapChain.lean) and
[GapCollision](GapCollision.lean).

Summing (1) over the rows now gives

$$
 B(x+1)+N(x)=B(x)+S_b(x)+P(x).
$$

For any $2i<x_0\le X$ the exact identity is

$$
 \boxed{B(X)+\sum_{x=x_0}^{X-1}N(x)
      =B(x_0)+\sum_{x=x_0}^{X-1}\big(S_b(x)+P(x)\big).}
$$

The top term of $B(X)$ is the extended change count in Section 1.
The lower rows can be retained in full, even when computing a
bound for the top row only. See [GapLayers](GapLayers.lean),
[GapSweep](GapSweep.lean), [GapApply](GapApply.lean) and
`BCert.GapCut.identity` in [GapExact](GapExact.lean).

## 4. A test without later target-row data

For a single row $i$ put $m=i-1$ and

$$
 G(z)=[\lfloor z/i\rfloor\text{ odd},\ H_m(z)=D_m(z)=0].
$$

For $y\ge x_0$ put $u=y+i$. Count the site once, as $U(y)=1$,
if any of these tests passes.

1. $C_m(u)=1$.
2. $E_m(u+1)=0$, $G(u+2)=1$, and at least one of $G(u)=0$ or $G(u-1)=1$.
3. $E_m(u+2)=0$, $G(u-1)=1$ and $G(u+1)=0$.

Then

$$
 \boxed{V\le A_i(x_0)+\sum_{y=x_0}^{X-1} U(y).}
$$

An increase in (1) requires $J_i(y)=1$ and $C_i(y)=0$.
If the preceding mark is absent, the mixed alternative is compulsory.
In the left case $H_i(u+2)=1$ implies $G(u+2)=1$. If $G(u)=1$,
then $H_i(u)=E_i(u)=0$ forces $H_i(u-1)=1$, giving the remaining
alternative. In the right case $H_i(u-1)=1$ excludes $H_i(u)$.
Since $H_i(u+1)=E_i(u+1)=0$, the gate $G(u+1)$ must be off.
The indicated preceding-row ordinary zeros follow from vertical
exclusion. [GapScreen](GapScreen.lean) and `GapCut.earlier` in
[GapApply](GapApply.lean) prove this from the game.

Take $a=1,n=k-2,x_0=2i\lceil k/7\rceil+1$. For every sufficiently
large odd prime $p$ and every $m'>0$, suppose that for some integer
$t>0$ the row $k=p^{m't+1}$ has the right side of this bound strictly
below $0.30(k-2)$. Then there is an infinite increasing sequence
above 2 whose **every two** members, together with 1 and 2, give a
set with all 15 nonempty subsets losing. This is `GapCut.family` in
[GapPowers](GapPowers.lean), using the [one-third theorem](third.md).
The hypothesis is unproved. Subsets with more than two additions
would still require further work.

## 5. Verification

The [axiom report](gaps-axioms.txt) covers 36 named theorems.
Only standard axioms occur. See the [Lean replay instructions](README.md#verification-and-replay).
The [direct checker](check_gaps.cpp) generates outcomes using legal
moves, including ties and the small triangular positions.
The [Python check](check_gaps.py) verifies the recorded counts and
compares the greedy rule with optimization over all assignments for
every binary supply and demand string with up to seven demands.

```sh
c++ -std=c++17 -O3 check_gaps.cpp -o check_gaps
./check_gaps 960 > gaps.txt
python3 check_gaps.py gaps.txt
```

* **Single row.** The direct test through $k=960$ covers 394,444,744
  cut steps from $2i+1$ to $X$ with $a=1$. For all 918 rows with
  $43\le k\le960$, the explicit score of Section 4 was below one
  quarter of $k-2$. Its largest ratio was $13/60$ at $k=62$.
  At $k=42$ the score was exactly $12/40$. In 35 of the 918 rows
  the early and final readings differed. For example, $k=253$ had
  29 changed sites, early count 20, preceding-row charge 3 and
  19 final changes.
* **Six rows.** On 229,578,056 cuts across strips of six rows there
  were 156,797 one-demand shortages and 94,631 longer shortages,
  with a maximum of five demands in one shortage. Counting all
  positive increments on individual rows gave 466,279. Combining
  the six rows before counting positive increments gave 228,560.
  The six-row test uses all cuts for $k\le180$. For larger rows
  it starts at $x_0-2i$ with $x_0$ as in Section 4.
* **Matching.** The independent search covers 43,690 binary instances.
  The optimization is for the two-neighbor relaxation in Section 3.

These finite calculations are separate from the formal theorems.

Work by gitfalconhub with Codex, including independent work on
matching, conflicts and position counts. For the game definition see
[the formalization credit to Sudharsan Rajendiran](../lean/BacherDefs.lean).
The [paired-row credits](paired-rows.md) include Ho2ru and UlteriorAI.
We make no priority claim.
