# Two necessary changes of pattern in Bacher's game

Use the losing indicator $P(a,b)$ for the multiset $\{1,2,a,b\}$.
For $k\ge5$ read the word

$$
 W_t(r)=P(4k,4(2kt+r)),\qquad 1\le r<k.
$$

Write $T=\lceil k/3\rceil+1$ and $F=W_T$. The earlier observation
theorem identifies $F$ with the same late word as the original
[paired-row test](paired-rows.md). A center $c$ of a word is an index
with entries $101$ at $c-1,c,c+1$.

## Two disjoint triples

**First reading.** Whenever $55440\mid k+1$,

$$
 W_1(2)W_1(4)\le W_1(3),\qquad W_1(6)\le W_1(7).
$$

In particular neither 3 nor 7 is a center in the first reading.
This holds at every positive multiple of 55,440 for $k+1$.
There is no lower cutoff on the multiple.

**Last creation.** If 3 and 7 are both centers of $F$ in this
progression, there must be two distinct changes, one at a site
$r\in[2,4]$ and the other at a site $r'\in[6,8]$. Each belongs to
the last update that creates the corresponding $101$. Each needs a
losing position with both variable heaps odd. The two positions have
*different total numbers of counters*, even if the two updates happen
at different times.

**Arithmetic consequence.** If there is no infinite sequence of
additional heaps above 2 with every two passing all 15 nonempty
subset tests together with 1 and 2, there is a whole arithmetic
progression beyond any prescribed lower bound, with arbitrarily
large prime rows, where $55440\mid k+1$ and both last creations
are necessary. See [TwoCreations](TwoCreations.lean). This follows
from the [two-end argument](twin-ends.md) at width nine. Its
divisibility tests include $2d\mid k+1$ for every $1\le d\le11$.

The first reading does not prevent new centers later. For example
$k=22$, outside the progression, gives $001$ then $101$ at sites
2–4. The task of excluding both necessary late events on the required
rows remains open. The pair target itself is only a step toward the
original infinite-set problem, which also tests larger subsets.

## Checking the first reading

Use $N=2(k+1)$, so $110880\mid N$. The ordinary, mixed and odd-odd
entries are $E_i(j)=P(2i,2j)$, $H_i(j)=P(2i,2j+1)$ and
$D_i(j)=P(2i+1,2j+1)$. Index the triangular part by
$(i,j)=(N-a,N+z-4)$ and a second part by
$(i,j')=(N-a,2N+z-4)$. In the second part keep only the ordinary
entry, called $T_a(z)$ in the certificates. In this paragraph $T_a(z)$
is a bit, distinct from the final time $T$.
Thus $W_1(r)=T_2(2r)$.

The [triangle rules](equal-heaps.md) in the first part use crossed
entries $E_{a+z-4}(N-a)$ and $H_{a+z-4}(N-a)$. The small row index
is at most 23. Odd rows use the settled parity law. On each even row
$i$ used here $2i\mid110880$. Read a representative column
congruent to $-a$ modulo $2i$ at or after the proved onset and
transport both entries by periodicity. This only needs the
[finite table](LeftTable.lean) up to ordinary heap sizes 44 and 505.
The table is checked against the move rules inside the Lean kernel.

On the second part the mixed gate at the preceding column is closed.
An ordinary one is therefore equivalent to three zeros, at
$T_{a+1}(z)$, $T_a(z-1)$ and the first-part ordinary entry $(a,z+a)$.
[LeftField](LeftField.lean) and [LeftRules](LeftRules.lean) derive
both sets of equations and the corner conditions.

The two finite propositional deductions are given in full as Lean terms.
The first uses the clipped ranges in [LeftCertificate](LeftCertificate.lean)
with [LeftLags](LeftLags.lean). The second uses the rectangular ranges
in [LeftHigh](LeftHigh.lean). A local satisfiability search helped find
these constraints. No solver result is an assumption of the proofs.
Each certificate permits arbitrary exterior values. [LeftGame](LeftGame.lean)
assembles the statements for the original game.

## Separating the witnesses

Take any final center $c$ missing from $W_1$, with $c\ge2$ and
$c+T<k$. Let $t<T$ be the last time $c$ is missing. At least one of
the following must occur.

* An outer entry $r=c-1$ or $c+1$ changes from zero to one.
* Both outer entries were already one, so $r=c$ changes from one
  to zero between two ones.

In either case the [earlier local rules](GameWindows.lean) give a
`Mark` at time $t$ and site $r$. Put $i=2k$ and $y=i(2t+1)+2r$.
The seven candidates for this mark are $D_{i-b}(y-j)$ with
$(b,j)$ in

$$
 (2,1),(1,2),(4,1),(3,2),(2,3),(1,4),(3,0).
$$

The observation is that $b+j$ is always 3 or 5. Thus a true entry
$D_p(q)$ has

$$
 p+q+5=2k(2t+2)+2u,\qquad u\in\{r,r+1\}.
$$

In particular $c-1\le u\le c+2$. Distinct centers at least four
apart have disjoint ranges of $u$, and different times cannot
identify the same sum within the ranges used here. The whole
position has $2(p+q)+5$ counters. See [LastHollow](LastHollow.lean)
and [HollowSum](HollowSum.lean).

## A bound for every interval in the initial part of a row

Fix $[a,a+n]$ with $a\ge1$ and $a+n+T\le k$. Count only centers
strictly inside. Let $I(v)$ count them in $v$ and let $V(v)$
count changes across the $n$ edges. Define $B(v)$ to count all
$11$ edges and those $00$ edges that are not immediately preceded
inside the interval by a one. Let $R$ be the number of centers in
$W_1$ absent from $F$.

For the count $S$, take distinct $u\in[a,a+n+1]$, forgetting
time. Include $u$ if at some update $t\to t+1$ with $1\le t<T$
there is a site $r\in\{u-1,u\}$ with the following properties.

1. An actual rise occurs at $r$, or a fall occurs there with
   $W_{t+1}(r-1)=W_t(r+1)=1$.
2. The seven-entry mark at $(t,r)$ holds, and some $D_p(q)=1$
   with $2k-4\le p<2k$ has the displayed sum for $(t,u)$.

Then

$$
 3V(F)+2B(F)+2R\le 2n+2I(W_1)+4S+2.
$$

In fact at most $2S$ new centers occur. For each $u$ the possible
centers lie in $[u-2,u+1]$, and adjacent centers are impossible.
[HollowProjection](HollowProjection.lean) and [HollowCount](HollowCount.lean)
make this a two-to-one count and keep the vanished centers.

For the remaining identity give a site state 1 on a one, 2 on
a zero immediately following a one in the interval, and 0 otherwise.
Then

$$
 3V(v)+2B(v)+\mathrm{state}(a)
 =2n+2I(v)+\mathrm{state}(a+n).
$$

This follows on each edge by the three possible states and the
next bit. The internal state values telescope. See
[IsolatedEdges](IsolatedEdges.lean). The bound retains the term $B(F)$,
which can also be dropped. It does not yet give the required
[asymptotic bound](third.md).

## Verification

All [40 named axiom checks](creation-axioms.txt) use only
`propext`, `Classical.choice` and `Quot.sound` or subsets of them.
See the [Lean replay instructions](README.md#verification-and-replay).

Run `python3 creation_check.py` beside `LeftTable.lean` for a
[separate check](creation_check.py). The script enumerates pairs
of copies in sorted multisets directly. It matched all 21,780
ordered table entries, checked the edge identity on the 65,534
binary words of lengths 1 through 15 and tested 705 game intervals
for $5\le k\le22$. There were six distinct new (row, center) pairs
and 92 occurrences with interval multiplicity. These small games
do not reach the first aligned row. The infinite arithmetic step
above uses the kernel-checked transport of the crossed values.

Work by gitfalconhub with Codex and independent agent analysis.
The [paired-row background](paired-rows.md) credits Ho2ru and
UlteriorAI. The [game definitions](../lean/BacherDefs.lean) are
credited to Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the problem. No priority claim is made.
