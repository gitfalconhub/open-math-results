# Counting changes by charging interrupted starts

We bound changes in the actual game by information from the preceding
two rows. The count allows a different cutoff at every site. A site
interrupted many times is charged just once in the set of affected
sites. Whether that set is sufficiently sparse is open.

Use the notation $P,i,T,F_k$ of [the odd-site test](rare-strings.md)
and put $m=i-1$, $X(t,r)=it+2r$. Write

$$
 E_j(x)=P(2j,2x),\quad H_j(x)=P(2j,2x+1),\quad
 D_j(x)=P(2j+1,2x+1),\quad Z_j=H_j\lor D_j.
$$

Define $G_t(r)=E_m(X(t,r)-1)$. A pulse at $(t,r)$ means
$Z_m(X(t,r)-2)=1$ and $Z_m(X(t,r)-1)=0$.
The [two-column rule](LastOdd.lean) proves $F_k(r)=1$ if a pulse
occurs at an odd $3\le t<T$ and $G_s(r)=1$ at every subsequent
even time through $T$.

## A bound using two earlier rows

Call time $s$ at site $r$ interrupted if, at $x=X(s,r)-1$,

$$
 E_{m-1}(x)=1 \quad\text{or}\quad
 B_m(x-1)=1,\qquad
 B_m(u)=[\lfloor u/m\rfloor\text{ odd}]\land\neg Z_{m-1}(u).
$$

Choose any nonnegative integer cutoff $c(r)$. A site is a start if
there is a pulse at an odd $3\le t<T$ with $t+1\ge c(r)$ and
$G_{t+1}(r)=1$. Call it struck if it is interrupted at any time
$c(r)<s\le T$. A struck site need not be a start.

On $n$ edges inside the word let $V$ be the number of changes,
$A$ the number of edges joining two starts, and $B$ the number
touching at least one struck site. Then

$$
 V+A\le n+B.
$$

On $[a,a+2n)$ count runs of $h$ starts on consecutive odd sites
with exactly the endpoint convention in [the string count](rare-strings.md).
Let $Q_h$ count their possible starting positions, with overlaps,
and let $U$ count struck odd sites. The actual number $R_h$ obeys

$$
 Q_h\le R_h+hU.
$$

These are `edgeCharge` and `startCharge` in [PulseGame](PulseGame.lean).
For the first inequality every edge between two unstruck starts
has both answers one. For the second each missing string must touch
one of the $U$ sites, which can spoil at most $h$ strings.
[PulseBudget](PulseBudget.lean) and [BlockCharge](BlockCharge.lean)
give the counts, including empty intervals.

## Why an unstruck start works

Suppose $G_{s-1}(r)=1$ and $x=X(s,r)-1$. Then $E_m(x-m-1)=1$.
This rules out $E_m(x-1)$ by the lag move and $E_m(x-m)$ by
adjacency. The only remaining obstacles are $E_{m-1}(x)$ and
$H_m(x-1)$. If there is no interruption, both are zero.
Induction gives the later guards needed for the two-column rule.

There is even an exact exception to the interruption test.
Given the same initial guard, $G_s(r)=1$ holds exactly when
$E_{m-1}(x)=0$ and either $B_m(x-1)=0$ or both gates at $x-1,x-2$
are open with $E_m(x-2)=0$. This follows from the
[one-bit recurrence](WestGate.lean). See [GuardMove](GuardMove.lean).

## Propagation from the side

For $r\ge2$, $s\ge4$, suppose $G_s(r-1)$ and $G_{s-2}(r+1)$
are both one. Then $G_s(r)$ is one exactly when there is no
interruption at $(s,r)$. Indeed the two supplied entries of row $m$
are at $x-2$ and $x-2m$. They rule out both predecessors $x-1$
and $x-m$. At $x-2$ the mixed state is also zero, so an open gate
at $x-1$ forces its mixed state to be one.
See [DiagonalGuard](DiagonalGuard.lean).

As an application take even $t\ge4$ and $N\ge0$ with $T=t+2N$.
Suppose the following conditions hold for $1\le a\le b<k$.

* All guards at time $t$ hold on $[a,b+N]$.
* At time $t+2j$, $1\le j\le N$, the guard at $a$ holds and
  no site in $(a,b+N-j]$ is interrupted.
* Each site in $[a,b]$ has a pulse at $t-1$.

Induction over time and then from left to right gives every needed
guard. The answer on $[a,b]$ is constant one and the number of changes
there is zero. See [GuardSlab](GuardSlab.lean) and `noChange` in
[PulseGame](PulseGame.lean). [GuardWave](GuardWave.lean) allows the
two propagation directions to be combined with fresh starts and
local resets at individual sites. Its certificates are sound for
counting strings by `checkedGrowth`.

## Scope

These are unconditional inequalities and sufficient local conditions
proved from the game. They give no uniform estimate on the number of
struck sites. See [axiom reports](strings-axioms.txt), the
[replay instructions](README.md#verification-and-replay) and
[earlier credits](earlier-rows.md). Work by gitfalconhub with Codex
and independent agent checks. No priority claim is made.
