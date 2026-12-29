# Tracing a change through every earlier reading

How often does the answer change when one heap increases by four
in [Bacher’s game](https://mathoverflow.net/questions/401753)?
We can trace each change through a sequence of positions in the
same row. Two traces cannot join or split. A trace can begin in the
middle of play, but each such start requires a **distinct signed
change** in one of two words.

The [earlier count](shared-positions.md) had to handle competing
requests for the same position. The key here is to look ahead in
the preceding row. That row decides which of three steps a position
can take. This also gives a separate test that uses **no answers
from the target row**. Both bounds, the exact counting identity and
the conversion to ordinary game outcomes are proved in Lean.
The asymptotic rates required in Section 6 remain open.

## 1. Three steps

Let $P(a,b)$ be the indicator of a loss for the player to move on
$1,2,a,b$. Write $E_i(j)=P(2i,2j)$, $H_i(j)=P(2i,2j+1)$ and
$D_i(j)=P(2i+1,2j+1)$. For fixed $r\ge3$ write

$
 A=E_r,\quad h=H_r,\quad B=E_{r-1},\quad
 G(z)=[\lfloor z/r\rfloor\text{ odd},\ D_{r-1}(z)=H_{r-1}(z)=0].
$

The [paired equations](paired-rows.md) at $t>r$ give

$
 A(t)=\neg(B(t)\lor A(t-1)\lor A(t-r)\lor h(t-1)),\qquad
 h(t)=G(t)\land\neg h(t-1)\land\neg A(t).
$

In particular $B$ has no adjacent ones and no pair of ones $r-1$
apart in the region used below. Put $M(t)=B(t+r-2)$ and
$U(t)=A(t-r-1)$. Throughout, $\uparrow f(z)$ means $f(z-2)=0,f(z)=1$.
A down arrow denotes the reverse. Both have **right endpoint** $z$.

| Type at $t$ | Required bits | Destination |
| --- | --- | --- |
| $K$ | $M(t)=0,\ \uparrow A(t)$ | $t+r+1$ |
| $L$ | $M(t)=1,\ \downarrow A(t-1)$ | $t+r-1$ |
| $C$ | $M(t)=0,\ B(t)=U(t)=U(t+2)=1$ | $t+2$ |

$K,L,C$ are indicators. Call an edge present when its test holds.
An ordinary one excludes the preceding-row one in the same column.
Thus at most one type can hold. In particular the destination, **if
an edge is present**, is determined by $M(t)$ and $B(t)$ alone, in
that order. An $L$ can only be followed by a $K$ if the path continues,
by adjacency and lag exclusion in $B$. A $C$ cannot be followed by
an $L$, since $U(t)=1$ excludes $A(t-1)$.

For $t\ge2r+4$ an incoming edge is one of
$K(t-r-1),L(t-r+1),C(t-2)$. At most one can occur. The first
and last require opposite values at $A(t-r-3)$. They both require
$A(t-r-1)=1$, whereas the middle requires $A(t-r-2)=1$. This proves
the path property. See [RiseShift](RiseShift.lean),
[RiseArc](RiseArc.lean) and [RiseRoute](RiseRoute.lean).

## 2. An exact count

At a cut just before $b=x+r+1$, count all edges passing from
a smaller position to a position at least $b$. In half-open intervals
the count is

$
 W(x)=K[x,x+r+1)+L[x+2,x+r+1)+C[x+r-1,x+r+1).
$

Let $I=[x+r+1,x+w+r+1)$ with $x\ge r+3$ and $w\ge0$. Write $N(I)$
for the number of starts (outgoing edge only) in $I$ and $R(I)$ for
the number of ends (incoming edge only). Then

$
 \boxed{W(x+w)+R(I)=W(x)+N(I).} \tag{1}
$

Moving the cut past a position adds its outgoing edge and subtracts
its incoming one. A path passing through that position contributes
zero to the difference, whatever its step sizes. See
[RiseCut](RiseCut.lean) and `terminal_loss` in [RiseArc](RiseArc.lean).

**Ordinary answers.** Set $r=2k$, $k\ge5$, $T=1+\lceil k/3\rceil$ and
take $a\ge1$. Put $a_0=2rT+2a$ and $X=a_0+1$. The ordinary word is

$
 F(j)=A(2rT+2j)=P(4k,4(2kT+j)).
$

At all columns $z>a_0$, $B(z)=[z\text{ odd}]$ by the
[earlier phase result](earlier-phase.md). Consequently $C$ contributes
zero to $W(X)$. For $0\le j<k$ the change from $F(a+j)$ to
$F(a+j+1)$ is a rise exactly at $K(a_0+2j+2)$ and a fall exactly
at $L(a_0+2j+3)$. These are all the possible contributions. Thus
$W(X)$ is **exactly** the number of changes on the extended $k$
edges starting at $a$. The usual $n$ edges with $a+n<k$ form a
subinterval. See [RiseTerminal](RiseTerminal.lean) and
`RiseTransfer.identity` in [RiseGame](RiseGame.lean).

## 3. What can start a path?

For a start at $t$ assign one of the following signed changes.

* **Type $L$.** Pay $\uparrow h(t-2)$.
* **Type $C$.** Pay $\uparrow B(t)$ or $\downarrow B(t+r-2)$.
* **Type $K$.** Pay $\uparrow B(t-1)$, $\downarrow B(t+r-2)$,
  $\downarrow h(t)$ or $\downarrow h(t-1)$.

Here is the proof, with all tests at $t\ge2r+4$.

1. In $L$, $A(t-3)=1$ excludes $B(t-3)$ and $U(t-2)$.
   Hence $U(t)=0$, or else there would be an incoming $K$.
   Also $M(t)=1$ excludes $B(t-1)$. The zero at $A(t-1)$
   therefore forces $h(t-2)=1$, a rise since $h(t-4)=0$.
2. A common case in $C$ and $K$ has $M(t)=0$ and
   $B(t-2)=U(t)=1$. Then $B(t-3)=0$, so the absence of an incoming
   $K$ gives $U(t-2)=1$. The absence of an incoming $C$ now requires
   $M(t-2)=1$. Pay the fall of $B$ at $t+r-2$.
   In $C$ the only remaining case is $B(t-2)=0$, giving its rise at $t$.
3. In $K$, $A(t)=1$ excludes $B(t),A(t-1),A(t-r),h(t-1),h(t)$.
   If $B(t-1)=1$, either it is a rise or $B(t-3)=1$ as well.
   In the latter case $A(t-3)=B(t-2)=0$. The lag $A(t-r-2)$
   cannot be one since that would give an incoming $L$. Thus
   $A(t-2)=0$ requires $h(t-3)=1$, paying its fall at $t-1$.
4. Otherwise $B(t-1)=0$. If $h(t-2)=1$, pay its fall at $t$.
   If it vanishes, the zero at $A(t-1)$ forces $U(t)=1$.
   Use step 2 if $B(t-2)=1$. Otherwise $U(t)=1$ excludes
   $A(t-r-2)$, so $A(t-2)=0$ forces $h(t-3)$ or $A(t-3)$.
   The former pays the fall at $t-1$. The latter would exclude
   $B(t-3),U(t-2)$ and give an incoming $K$.

A rise of $B$ ending at $t$ could only be used twice by $C(t)$
and $K(t+1)$. But $U(t+2)=1$ in $C(t)$ excludes $A(t+1)$ by lag.
Two uses of a mixed fall would require adjacent ordinary ones.
Each other signed payment determines the requesting position uniquely.
The rise and fall at the two sides of a single one are different
payments. See [RiseLong](RiseLong.lean), [RiseShort](RiseShort.lean)
and [RiseSigns](RiseSigns.lean).

## 4. An earlier-row forecast

At $z\ge r+3$ an ordinary one requires

$
 V(z)=\neg B(z)\land(\neg G(z-1)\lor G(z-2)).
$

Indeed $A(z)=1$ excludes both bits at $z-1$, so an open mixed
test there must be blocked by $h(z-2)$. Two ordinary ones with
an intervening zero require
$Q(z)=V(z)\land V(z+2)\land\neg G(z+1)$.

To recognize a possible start at $t\ge2r+6$, test the following
conditions using **only the preceding row**. Write $O(t)$ for
the union. The alternatives within a row of the table count once.

| Condition | Additional tests, all required |
| --- | --- |
| $M(t)=1$ | $V(t-3),G(t-2)$ |
| $M(t)=0,B(t)=1$ | $Q(t-r-1)$ and either $B(t-2)=0$ or $M(t-2)=1$ |
| $M(t)=B(t)=0$ | $V(t)$ and any one of the four tests below |

The last row uses these four alternatives.

1. $B(t-1)=1$, $B(t-3)=0$.
2. $B(t-2)=M(t-2)=1$ and $Q(t-r-3)$.
3. $B(t-1)=0$, $G(t-2)=1$ and at least one of
   $B(t-2),V(t-3),V(t-r-2)$ holds.
4. $B(t-2)=0$, $G(t-3)=1$, $G(t-1)=0$ and either
   $B(t-1)=1$ or $V(t-r-1)$.

Each test follows from Section 3. In particular if $h(t-2)=1$
then $h(t-3)=0$, so the zero at $A(t-2)$ must have an ordinary
blocker. If $h(t-3)=1$ then $h(t-2)=0$ and the zeros at
$A(t-1),h(t-1)$ require $G(t-1)=0$.

Consequently at $r=2k$, $r+5\le x\le X$, writing
$I=[x+r+1,X+r+1)$ and taking $n\le k$, we have

$
 \boxed{\operatorname{changes}(F;a,n)+R(I)
 \le W(x)+\sum_{t\in I} O(t).} \tag{2}
$

Dropping $R(I)$ gives a bound with only one early stretch of $A$.
Indeed $W(x)$ needs $A$ only on $[x-3,x+r]$.
The proof is in [RiseGate](RiseGate.lean), [RiseScreen](RiseScreen.lean),
[RiseBound](RiseBound.lean) and `ordinary` in [RiseGame](RiseGame.lean).

## 5. Projecting the possible starts

There is a second way to use the same proof. A candidate start can
propagate to only one later position per step. Even if that position
also has its own start test, mark it only once.

Scan $t$ from $x$ through $a_0+2n+1$. The following instructions
use only the preceding row.

1. For $t<2r+4$ allow the position. At later positions require
   $V(t-3)$ if $M(t)=1$, $Q(t-r-1)$ if $M(t)=0,B(t)=1$, and $V(t)$
   otherwise. These are necessary for the three types in Section 1.
2. Mark an allowed position if $t<x+r+1$, or it receives a mark from
   an earlier position, or it passes $O(t)$ at $t\ge x+r+1$.
3. Send the mark to the unique destination specified by $M(t),B(t)$.
   Ignore destinations past the end of the scan.

One optional refinement at step 2 is to initialize only positions
with an actual edge in $[x,x+r+1)$. For this refinement, ignore incoming marks inside the initialization
interval. Only marks sent outside it propagate. An initial carry at
$t<x+r-1$ cannot send a mark across this cut. The checker retains
even these harmless entries.
The all-allowed initialization requires no target-row entries.

Induction shows that every position with an actual outgoing edge
is marked. Past the initial interval, either a start passes the test
or an incoming edge supplies the mark. See [RiseReach](RiseReach.lean).

At edge $j$ from $F(a+j)$ to $F(a+j+1)$, allow a rise when the
position $a_0+2j+2$ is marked and a fall when $a_0+2j+3$ is marked.
These are the two endpoints from Section 2. Starting from each
possible first bit, change whenever the corresponding direction
is allowed. Use the larger count, denoted $D^*$.

$
 \boxed{\operatorname{changes}(F;a,n)\le D^*.} \tag{3}
$

In fact $D^*$ is the maximum among all words obeying just these
directional permissions. With fixed initial bit, at each step a
competitor’s change count plus one if it currently differs from
the greedy word is at most the greedy change count. When the words
agree, a competitor change is allowed only if the greedy word
changes. When they differ, a single change by either makes them
agree. This proves the assertion by induction. No claim about
realizability of an optimizing word as game data is needed.
See [RiseGreedy](RiseGreedy.lean), [RiseProject](RiseProject.lean)
and `prior_bound` in [RisePrior](RisePrior.lean).

## 6. Which threshold would suffice?

For every sufficiently large odd prime $p$ and every positive integer
$m$, suppose we can choose $d>0$ at $k=p^{md+1}$ to achieve either
one of the following uniform tests.

* Use (2) at $a=1$, $x=(2\lceil k/7\rceil+1)r-1$. It suffices that
  $W(x)+\sum O(t)<0.30(k-2)$.
* Use (3) at some $1\le a\le a+n<k$ with $n^2\ge k$ and some
  $r+5\le x\le X$. It suffices that $D^*<0.30n$.

Either hypothesis implies an infinite increasing sequence above
2 whose **every pair**, together with 1 and 2, gives all 15 nonempty
subsets losing. Both implications use [the one-third result](third.md).
See `criterion` in [RisePower](RisePower.lean) and `prior_sufficient`
in [RisePrior](RisePrior.lean). Neither hypothesis has been proved.
The original problem asks for all nonempty finite subsets, including
those with more than two new heaps.

## 7. Independent checks

The [axiom report](rise-axioms.txt) covers 54 named theorems.
Only standard axioms occur in their dependencies. The
[Lean replay instructions](README.md#verification-and-replay) include
all modules. The [legal-move checker](check_rise.cpp) builds the
positions from the rules of play. For (3) it also compares the greedy
calculation with a two-state maximum over permitted moves.
The [summary script](check_rise.py) verifies the totals and thresholds.

```sh
c++ -std=c++17 -O3 check_rise.cpp -o check_rise
./check_rise 960 > rise.txt
python3 check_rise.py rise.txt
```

**Path identity.** We checked 452,748,950 single-column steps on
paired rows $5\le r\le1920$. For this comparison put
$k'=\lceil r/2\rceil$. The scan ends at $2r(1+\lceil k'/3\rceil)+3$.
It starts at $r+5$ for $r\le300$ and
$(2\lceil k'/7\rceil+1)r-1$ thereafter. The 42,132 starts used
21,766 distinct ordinary changes and 20,366 distinct mixed changes.
There were 48,302 ends. The checker found no multiple incoming edge.

**Ordinary words.** The next comparisons take $5\le k\le960$,
$a=1$ and $n=k-2$. For (2) use the cut in Section 6.

* There were five path starts after this cut. One each occurred at
  $k=238,252$ and three at $k=313$. Six paths ended. The earlier-row
  forecast $O$ made 23 offers on nine rows. At $k=252$ the coarse test
  obtained by relaxing the mixed signs in [RiseLong](RiseLong.lean)
  to open gates gave 87 offers. Applying Section 4 reduced this to six.
* The right side of (2) was below a quarter of $k-2$ on **every**
  $35\le k\le960$. Its maximum ratio on this range was $9/40$ at
  $k=42$. This includes the cost of the two extra edges and drops
  the credit for paths that ended.
* For (3) start at $x=r+5$ with no target-row information. The
  directional bound was below $0.30(k-2)$ on all $278\le k\le960$,
  with maximum ratio $80/277$ at $k=279$. At $k=960$, 302 edges
  had at least one permission, but only 121 switches fit in one word.
  The game had 61.
* Initializing (3) with the actual edge indicators at the Section 6
  cut recovered the exact number of changes in **955 of 956** rows.
  The exception was $k=188$, with 18 allowed and 17 actual.
  The total numbers of changes were 41,349 in the game, 78,209 in
  the preceding-row bound and 41,350 with initialization.

These finite comparisons do not establish either growth hypothesis.

Work by gitfalconhub with Codex, including independent derivations of
the signed transfers, overlap checks and earlier-row tests. The game
is due to Roland Bacher. See [the formalization credit to Sudharsan
Rajendiran](../lean/BacherDefs.lean) and [paired-row credits](paired-rows.md)
including Ho2ru and UlteriorAI. We make no priority claim.
