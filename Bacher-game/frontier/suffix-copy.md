# A bound one reading earlier on the last two thirds

Take $k=3q+1\ge37$. In [Roland Bacher’s game](https://mathoverflow.net/questions/401753)
write $P(a,b)$ for a loss on $1,2,a,b$. Read the outcomes at

$$
 W_t(r)=P(4k,4(2kt+r)),\qquad 1\le r<k .
$$

Use $u=W_{q-1}$ for the early reading and $F=W_{q+1}$ for the final
one. The latter already agrees with all later readings by the
[period estimate](earlier-phase.md). Write $V(A;a,n)$ for the number
of unequal neighbors in a word $A$ from $a$ through $a+n$, counting
$n$ edges. The earlier [suffix result](suffix-transfer.md) gave
$F=W_q$ on the last $2q$ sites. The result here compares with $W_{q-1}$.

## An unconditional game inequality

**Whenever $q+3\le r\le3q$ and $F(r-1)\ne F(r)$, we have $F(r)=u(r)$.**
Consequently for all $q+2\le a\le a+n<k$,

$$
 \boxed{V(F;a,n)\le V(u;a,n)+1.}
$$

The added one is a single endpoint cost, even for arbitrarily long
intervals. More precisely put $d_j=[F(j)\ne u(j)]$ and count the
edges $j=a,\ldots,a+n-1$ satisfying

$$
 u(j)\ne u(j+1)=F(j)=F(j+1).
$$

If there are $e$ such edges, then

$$
 V(F;a,n)+d_{a+n}+2e=V(u;a,n)+d_a.
$$

To check the accounting, look at one step. If $F$ changes, the right
end agrees with $u$, so it costs one earlier change or one incoming
disagreement. If $F$ stays fixed, a change of $u$ creates a disagreement
or removes one. In the latter case the edge contributes to $e$.
Sum these identities. [BeltGame](BeltGame.lean) proves the copy rule
and the accounting, using the [binary identity](ForceBalance.lean).

## Why the right end agrees

The key test is local despite the distance between the readings.
Put $i=2k$. In [paired coordinates](paired-rows.md) read columns

$$
 x=(2q+1-t)i+2r+z-24
$$

on physical rows $i-a$ for $0\le a\le5$. In the ordinary row $a=0$,
$(t,z)=(1,24),(1,22),(3,24)$ give $W_q(r),W_q(r-1),u(r)$.
The within-row lag $x-(i-a)$ has coordinates $(t+1,z+a)$.
The open or closed gate in each mixed update depends on the parity
of $\lfloor x/(i-a)\rfloor$.

We split at $r=2q+1$. The same coordinate bounds cover each side
including its endpoints. For example the identity

$$
 x-(i-a)(2q-t+d)=i+2r+z-24+a(2q-t+d)-di
$$

makes each bound affine in $q,r$ for fixed $a,t,z,d$. Substitute
the relevant endpoint of the range for $r$, check $q=12$, and check
the slope. [BeltGeometry](BeltGeometry.lean) formalizes these tests.
[BeltPhysics](BeltPhysics.lean) and [BeltView](BeltView.lean) supply
the paired recurrence, zeros in the preceding odd rows, parity on a
closed quotient, and the settled laws on the lower pair.

Now suppose the two $W_q$ bits differ and the right one disagrees
with $u$. In each band those hypotheses and the local laws imply
the empty clause. [BeltCopy](BeltCopy.lean) contains both proofs.
For $q+3\le r\le2q+1$ there are 122 input and 44 derived clauses.
For $2q+2\le r\le3q$ there are 58 input and 36 derived clauses.
These are proofs about arbitrary bits satisfying the stated laws.
CaDiCaL supplied hints. [FlowReplay](FlowReplay.lean) rebuilds the
implications inside Lean. The [suffix agreement](suffix-transfer.md)
identifies both $W_q$ bits with their final values.

## A sufficient test for the two-addition family

Let $\mathcal F$ denote an infinite increasing sequence of integers
above 2 such that every two terms together with 1 and 2 give a good
set. All 15 nonempty subsets of each such four-element set must be
losing. The original problem asks about all finite subsets of an
infinite set.

Suppose $\mathcal F$ fails. For each integer $D\ge2$ there is an
integer $m>0$ such that for every integer $X\ge1$ there are arbitrarily
large primes $p\equiv1\pmod6$ for which **every** $k=p^{mt+1}$ with
$t\ge1$ satisfies both

$$
 (9X+1)V(u;1,k-2)>2X(k-2)
$$

and

$$
 (3X+1)V(u;a,n)>Xn
 \qquad(q+2\le a,\ a+n<k,\ n^D\ge k).
$$

Indeed apply the [one-third bound](third.md) with higher accuracy
in a refinement of the class $1\bmod3$. Use the copy bound on each
interval. For the whole row use the $2q-2$ edges in the suffix,
which give a lower bound for the cost of the whole early word.
[BeltRates](BeltRates.lean) tracks the finite margins and
[BeltPower](BeltPower.lean) proves the quantifiers, including the
choice of $m$ before $X$.

Thus for every sufficiently large prime $p\equiv1\pmod6$ and every
$m>0$, it would suffice to find **one** $t\ge1$ with a whole early
rate at most $1/5$. Alternatively it suffices to find **one** eligible
suffix interval on such a power with rate at most $3/10$ (take $X=3$).
A constant interval of $n+1$ sites with $n^D\ge k$ for a single fixed
$D\ge2$ would do, as formalized in [BeltRun](BeltRun.lean).
The existence of these intervals for unbounded primes remains open.

## Verification

See the [Lean replay instructions](README.md#verification-and-replay)
and [axiom report](suffix-axioms.txt). The 27 endpoints in the eight
new modules use at most `propext`, `Classical.choice` and `Quot.sound`.

[check_suffix.py](check_suffix.py) recovers the input clauses, checks
the propagation steps and tests the coordinates on sample rows. The
separate [move counter](check_suffix.cpp) evaluates legal moves from
the base cases and checks the signed equality on every nonempty
eligible interval. From this directory run

```sh
python3 check_suffix.py
c++ -std=c++17 -O3 check_suffix.cpp -o check_suffix
./check_suffix 960 > suffix.txt
python3 check_suffix.py suffix.txt
```

For all 308 eligible rows through $k=960$ the direct calculation
covered 101,332 suffix edges and 21,589,414 nonempty intervals.
The early and final words agreed even outside the suffix in this
finite sample. Thus it does not exercise the nonzero loss terms.
The largest whole early rate was $40/218$ at $k=220$. Every suffix
contained a constant stretch spanning at least $\lceil k^{1/3}\rceil$
edges. For $\lceil\sqrt{k}\rceil$ edges the only exception was
$k=106$, whose longest constant stretch there spanned ten edges.
An eleven-edge interval there cost just one change. These computations
give no uniform estimate for untested rows.

Work by gitfalconhub with Codex, including independent agent analysis
of the two bands. The [game definitions](../lean/BacherDefs.lean)
credit Sudharsan Rajendiran. See the [paired-row credits](paired-rows.md)
for Ho2ru and UlteriorAI and the [arithmetic argument](third.md) for
the earlier results used here. We make no priority claim.
