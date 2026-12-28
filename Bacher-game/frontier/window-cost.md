# How often can a row change?

For a row of Bacher's game, one can bound the final number of changes
using an earlier row and a list of exceptional sites. Each site on
that list is used just once no matter how often it misbehaves.
The bound is local. Its numerical strength depends on how many
exceptions survive in the chosen interval.

## Ordinary positions and the bound

As in [the earlier row calculation](earlier-rows.md), let $P(x,y)$
mean that the position $1,2,x,y$ is losing for the player to move.
Write $E_i(j)=[P(2i,2j)]$ and $D_i(j)=[P(2i+1,2j+1)]$. For $k\ge5$ put

$$
 h=1+\lceil k/3\rceil,\qquad
 W_n(r)=E_{2k}(4kn+2r),\qquad F_k(r)=W_h(r).
$$

Use integer sites $I=[a,a+d]$ with $1\le a$ and $a+d+h\le k$.
Count changes $V_I$ on the $d$ edges entirely in $I$. Choose any
earlier cut $1\le u\le h$. For $u\le n<h$, write $W=W_n$ and
$W'=W_{n+1}$. Mark site $r$ at this step if at least one of

$$
 D_{i-b}(y-c),\qquad i=2k,\quad y=i(2n+1)+2r,
$$

is 1, with $(b,c)$ in
$\{(2,1),(1,2),(4,1),(3,2),(2,3),(1,4),(3,0)\}$.
These are seven ordinary positions of opposite index parity.

Call a site active if, on some marked step, either

* $W(r)=0$ and $W'(r)=1$, or
* $W'(r-1)=1$, $W'(r)=0$ and $W(r)=W(r+1)=1$.

Each of these events forces a mark. For an edge inside $I$, let
$c_r=2$ if either endpoint was active, and otherwise let
$c_r=[W_u(r)\ne W_u(r+1)]$. Then

$$
 V_I(F_k)\le \sum_{r=a}^{a+d-1} c_r
       + [F_k(a)=0]+[F_k(a+d)=0].
$$

One may also charge every site ever marked, with no event test.
This version can be much less precise. Neither form yet bounds
the cost by a sublinear function of $k$ uniformly. The
[prime-power argument](prime-power-runs.md) gives one sufficient
target for how small this cost would have to be.

## Why it works

The local move rules imply two statements wherever the seven
odd-odd tests are clear. A final 1 has a predecessor 1 at the same
site. Also a current 1 immediately to the left and two old 1s here
and to the right force a current 1 here. These are the contrapositives
of the two events above. The condition on $I$ keeps both relevant
integer quotients on the correct side of their next boundary.

On any interval of inactive sites with final 1s at both ends,
both endpoints are therefore 1 throughout the history from $u$.
If the interval was solid 1s at $u$, it remains so. Prove this
one time step at a time, scanning left to right up to the protected
right endpoint. A final zero between two final 1s therefore requires
either an incident charged edge or an old zero between two old 1s.
In either case the edges between these guards have total cost at
least two. Charge each maximal internal zero run separately. Their
edge intervals are disjoint, even when two runs share a guard.
The two endpoint terms cover the unguarded runs. This also works
when the interval is a single site or contains no 1.

## A specific obstruction near the beginning

For $k\ge139$ with $70\mid k+1$, the earlier word $W_1$ cannot read
$1010$ at sites 4 through 7. The input is the exact calculation
$P(20,116),P(28,220),P(28,217)$, propagated using the period theorem
and applied through the full game rules. The three calculations use
a kernel-evaluated finite table whose correctness is proved by induction
on the moves. In particular a heap reduced to zero is removed.

A final $101$ at sites $r-1,r,r+1$ with $r\ge2$ and $r+h<k$
must already be present at time 1 unless one of these three sites
was marked. To see this, propagate the two guards back one step.
If the old middle were 1 then the second local rule would preserve it.
Iterate. Apply this to $r=5$ and $r=7$. On these aligned rows a final
$10101$ on sites 4 through 8 requires a mark at some site 4 through 8
at some step $1\le n<h$.

By the [opposite-ends result](twin-ends.md), failure of the infinite
pair-compatibility condition would force that mark on every row of
a certain arithmetic progression. We do not know how to exclude
such marks.

## Verification

* [WarmRows](WarmRows.lean) and [WarmGame](WarmGame.lean) prove the
  three small calculations directly from the game.
* [SecondRules](SecondRules.lean) and [SecondGame](SecondGame.lean)
  prove the early pattern exclusion. [Retention](Retention.lean) and
  [Hollows](Hollows.lean) yield the necessary mark on a progression.
* [Windows](Windows.lean) and [NoSplit](NoSplit.lean) give the
  deterministic change-count lemma. [GameWindows](GameWindows.lean)
  proves `BCert.Row12.Warm.activeBound` and `edgeBound` for the
  actual probes, via `Early.quick`.

See the [axiom report](window-axioms.txt) and
[replay instructions](README.md#verification-and-replay).
The elementary window arguments here build on
[Ho2ru's row method and other earlier work](earlier-rows.md),
including UlteriorAI and the formalization by Sudharsan Rajendiran.
This is AI-assisted work by gitfalconhub on
[Roland Bacher's question](https://mathoverflow.net/questions/401753).
No claim of priority or resolution of the infinite-set question is made.
