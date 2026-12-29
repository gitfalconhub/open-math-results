# How many answers change in a chosen interval?

Write $P(a,b)$ for a loss on $1,2,a,b$ in
[Roland Bacher’s game](https://mathoverflow.net/questions/401753).
Read $F_k(i)=P(4k,4(2kT+i))$, with $T=1+\lceil k/3\rceil$.
Let $V_k(a,n)$ count changes between adjacent answers from $a$ to $a+n$.
There are $n$ edges. No edge joins the ends of the interval.

[The path count](rise-paths.md) measured a full period of changes
and gave an upper bound for shorter stretches. Here we obtain an
**exact identity on any chosen interval** $1\le a$, $a+n<k$, $k\ge5$.
Both the upward and downward errors in an early estimate now have
bounds using only the preceding row. We also prove a separate
certificate that can pin down every change from sparse local tests.

## 1. Where a path lands

Put $r=2k$, $A(t)=P(2r,2t)$, $h(t)=P(2r,2t+1)$,
$B(t)=P(2r-2,2t)$, $M(t)=B(t+r-2)$. Use the [previous notation](rise-paths.md#1-three-steps)
$G,V,Q,O$ for the mixed gate, possible one, possible pair and
possible start respectively. Thus

$$
 \begin{aligned}
 G(t)&=[\lfloor t/r\rfloor\text{ odd}]\, [P(2r-2,2t+1)=P(2r-1,2t+1)=0],\\
 V(t)&=\neg B(t)\land(\neg G(t-1)\lor G(t-2)),\\
 Q(t)&=V(t)\land V(t+2)\land\neg G(t+1).
 \end{aligned}
$$

Recall that a vertex $t$ has at most one incoming and one outgoing
edge. The outgoing types are

| Type | Condition | Destination |
| --- | --- | --- |
| $K$ | $\neg M(t)$, $A(t-2),A(t)=0,1$ | $t+r+1$ |
| $L$ | $M(t)$, $A(t-3),A(t-1)=1,0$ | $t+r-1$ |
| $C$ | $\neg M(t)$, $B(t)=A(t-r-1)=A(t-r+1)=1$ | $t+2$ |

Even at an empty vertex define $d(t)$ by taking the $L$ destination
if $M(t)=1$, the $C$ destination otherwise if $B(t)=1$, and the
$K$ destination otherwise. These choices use $B$ alone.

Let $s=2rT+2a$, $X=s+1$, $R=X+r+1$. For $t<R$ set
$w(t)=w(d(t))$. For $t\ge R$ set $w(t)=[t<R+2n]$.
This finite backwards computation assigns weight one just when
the first destination at or beyond $R$ is in the chosen range.

At a cut just before $x+r+1$, count all present edges crossing
that cut with weight $w$ evaluated at their **destination**. Call
this $J(x)$. The starting ranges, inclusive, are $[x,x+r]$ for $K$,
$[x+2,x+r]$ for $L$, and $[x+r-1,x+r]$ for $C$.
Only the $r+3$ ordinary bits $A(x-2),\ldots,A(x+r)$ and earlier-row
data are needed.

For $r+3\le x\le X$, put $I=[x+r+1,R)$.
Let $S(t)$ indicate an outgoing edge with no incoming edge and
$D(t)$ the reverse. Then

$$
 \boxed{V_k(a,n)+\sum_{t\in I}w(t)D(t)
       =J(x)+\sum_{t\in I}w(t)S(t).} \tag{1}
$$

To prove this, move the cut one column. The edge leaving the count
at $t$ has weight $w(t)$, the edge entering it has weight $w(d(t))$,
and these agree. Summing gives the identity with $J(X)$ on the left.
At the final cut $B$ is one exactly on odd columns. There are no
carries. The rise at edge $j$ starts at $s+2j+2$ and lands at
$R+2j+1$. The fall starts at $s+2j+3$ and lands at $R+2j$.
Thus $J(X)$ counts exactly the $n$ edges, including the case $n=0$.
See [RouteWeight](RouteWeight.lean), [RouteInterval](RouteInterval.lean),
[RouteRead](RouteRead.lean), [RouteEdges](RouteEdges.lean)
and `Track.local_identity` in [RouteGame](RouteGame.lean).

## 2. The price of a missing path

For $t\ge2r+6$ put
$$
 Z(t)=V(t-4)\lor G(t-4)\lor
       \big(B(t-2)\land\neg M(t-2)\land Q(t-r-3)\big).
$$
Define $U(t)$ in this section as the following test for an end.
It is true when **either** of the following holds.

* $B(t-1),G(t-1),V(t-r-2)$ all hold.
* $B(t-3)=0$, $V(t-r-1)=1$, and the following condition holds.
  If $M(t)=1$, require $Z(t)$. Otherwise require at least one of
  $B(t)$, $G(t-1)$, or $\neg B(t-2)\land Z(t)$.

**Proof that $D(t)\le U(t)$.** For an incoming $L$ we have
$B(t-1)=A(t-r-2)=1$, $A(t-r)=0$. These exclude $M(t),B(t),A(t-1),A(t-2)$.
The [ordinary recurrence](rise-paths.md#1-three-steps) gives a
new $K$ unless $h(t-1)=1$, which requires $G(t-1)$.

An incoming $K$ or $C$ gives $B(t-3)=0$ and $A(t-r-1)=1$.
Hence $A(t-1)=A(t-r)=0$. In either case $A(t-3)=0$ implies $Z(t)$.
For $C$ the last clause of $Z$ holds outright. For $K$ the lag
$A(t-r-3)$ vanishes, so a zero at $t-3$ requires $A(t-4)$ or $h(t-4)$.
When $M(t)=1$, failure of the outgoing $L$ forces that zero.
Otherwise $B(t)$ suffices, or $A(t-2)=1$ gives both $B(t-2)=0$ and
$A(t-3)=0$. In the remaining case a missing $K$ forces $h(t-1)$.

For $x\ge r+5$, (1) and the [start test $O$](rise-paths.md) give
$$
 \boxed{J(x)-\sum_{t\in I}w(t)U(t)
     \le V_k(a,n)\le J(x)+\sum_{t\in I}w(t)O(t).} \tag{2}
$$
In particular if neither test ever fires on a selected path, the
initial estimate is exact. See [RouteStop](RouteStop.lean),
[RouteStatus](RouteStatus.lean) and `Track.squeeze` in
[RouteBounds](RouteBounds.lean).

## 3. Recovering individual changes

We can also work forward. Initialize the crossing edges at the
first cut. For a later vertex, take the OR of the signals sent there.
If that incoming signal is one and $U$ is false, the outgoing
signal must be one. If it is zero and $O$ is false, the outgoing
signal must be zero. Else try to settle the bit with local evidence.

Here is one source of evidence. Mark the known ones in the initial
window as pins. A pin at $z-r-1$ forces $A(z)=1$ when $z\ge2r+1$,
$B(z)=G(z-1)=0$. Indeed the pin kills $A(z-1)$ by the lag rule
and $A(z-r)$ by adjacency. In turn, any certified one excludes both
neighbors and the position $r$ columns later, wherever the ordinary
recurrence applies. A failed $V$ test also rules out a one.
These are the initial facts in [RoutePins](RoutePins.lean).

Further rounds use the two row equations. A known blocker suffices
to prove a zero. Proving a one needs every required condition.
Leave a bit unresolved if neither rule applies. A local decision
can be checked without expanding unrelated positions.
[RouteFacts](RouteFacts.lean) proves soundness for every number of
rounds, and [RouteDecision](RouteDecision.lean) proves the corresponding
outgoing-edge tests.

To allow incomplete decisions carry two signals, lower and upper.
For a lower mark require proof of presence or a lower incoming mark
with $U=0$. To exclude an upper mark require proof of absence or
no upper incoming mark and $O=0$. Send each along $d$.
Induction gives a lower and upper count of changes. The upper
permissions also admit the [directional greedy bound](rise-paths.md).
If the two counts agree the result is exact. See
[RouteEnvelope](RouteEnvelope.lean), [RouteTally](RouteTally.lean),
[RouteRange](RouteRange.lean), and `Track.interval` and `Track.recover`
in [RouteCheck](RouteCheck.lean).

## 4. What would finish the pair question?

The [one-third theorem](third.md) applies directly to (2). It suffices
that for each sufficiently large odd prime $p$ and every $m>0$, some
$t>0$ gives $k=p^{mt+1}$ with **one** eligible interval of $n$ edges,
$n^2\ge k$, and some cut $r+5\le x\le X$ giving the upper bound in
(2) strictly below $0.30n$. See `Track.enough` in
[RouteBounds](RouteBounds.lean). This growth condition remains unproved.
The conclusion would concern any two additional heaps together with
1 and 2. Bacher asks for every nonempty finite subset, including
subsets involving more than two additional heaps.

## 5. Verification

The [axiom report](track-axioms.txt) covers 33 named theorems. Their
dependencies use only standard axioms. See the
[Lean replay instructions](README.md#verification-and-replay).

The following **finite test** is separate. The [checker](check_track.cpp)
first generates losing positions from the legal moves. It checks
(1) separately at both orientations of every edge. It also runs
the forward rule twice, once with initial evidence alone and once
with additional local rounds. Each comparison with the legal table
is an assertion, never an input to the next decision.

```sh
c++ -std=c++17 -O3 check_track.cpp -o check_track
./check_track 960 > track.txt
python3 check_track.py track.txt
```

For $5\le k\le960$ take $a=1$, $n=k-2$,
$x=(2\lceil k/7\rceil+1)r-1$. The [summary script](check_track.py)
checks the totals and the reported thresholds.

* The 956 rows had 41,349 changes on 459,358 edges. Their initial
  weighted counts totaled 41,350. There were five selected starts
  and six selected ends. Only $k=188,252,313$ needed a nonzero net
  correction.
* Neither test fired on any selected path for 948 rows. Across all
  225,796,380 cut steps there were 22 selected start offers and 133
  selected end offers. At $k=257$, both offers fell outside the
  interval.
* For $35\le k\le960$ the upper side of (2) was at most $9/40$ of the
  available changes, with equality at $k=42$. The length restriction
  matters. This finite maximum is not a claimed universal constant.
* On the forward pass, 30 of 225,792,556 positions after initialization
  required a local decision. The initial rules settled 14. The other
  16 resolved within 41 additional rounds, the deepest at $k=252$.
  This determined every oriented edge correctly. Even without those
  additional rounds, the directional greedy upper count with the
  initial evidence agreed with the actual count on every row.
  The separate lower count with initial evidence alone totaled
  41,342. Greedy equality here is an observation, not a general
  consequence of upper permissions.

For example, the [earlier forecast](rise-paths.md#7-independent-checks)
allowed one extra change at $k=188$. Take $r=376$, $z=21020$ and
$t=z+r$. The initial ones at $z-4,z$ force $A(t-3)=1$ by the
transport rule and $A(t)=0$ by lag exclusion. The former gives
$A(t-2)=0$. At $t$ the eligible type is $K$, and at $t+1$ it is $L$.
Neither can occur. This removes both spurious permissions.

Work by gitfalconhub with Codex. The problem is due to Roland Bacher.
See the [game formalization credit to Sudharsan Rajendiran](../lean/BacherDefs.lean)
and the [paired-row credits](paired-rows.md), including Ho2ru
and UlteriorAI. We make no priority claim.
