# Counting changes with different starting times

Consider [Roland Bacher’s game](https://mathoverflow.net/questions/401753).
For a fixed first variable heap, how often do the answers for four heaps
$1,2,a,b$ change as we increase $b$ by four in the eventual regime?

We prove upper bounds for every interior interval. One test reads **only
the preceding paired row**. Another lets each edge choose its own
observation time. There is a cost to switching times, and it depends on
the direction of the switch. We give a two-pass algorithm for the
resulting bound and prove its correctness in Lean.

In a finite check through $k=612$, the preceding-row test gives fewer
than 30% changes on the full interval for every $63\le k\le612$.
The corresponding assertion for arbitrarily large rows is **open**.
The last section explains why a suitable asymptotic bound would matter.

## Rows and notation

Use the [paired rows](paired-rows.md) and [earlier period](earlier-rows.md).
Let $P(a,b)$ indicate a loss for the player to move on $1,2,a,b$.

$$
 E_i(x)=P(2i,2x),\quad H_i(x)=P(2i,2x+1),\quad
 D_i(x)=P(2i+1,2x+1),\quad Z_i=H_i\lor D_i .
$$

For $k\ge5$ put $i=2k$, $m=i-1$ and $T=1+\lceil k/3\rceil$.
The word at time $j\ge1$ is $W_j(r)=E_i(2ji+2r)$.
The final word is $F_k=W_T$. Use the interval $[a,a+n]$ with
$1\le a$ and $a+n<k$. Write $V$ for the number of changes on its
$n$ edges in $F_k$. A rise is 01 and a drop is 10.

For each step $j\to j+1$ and site $r$, write

$$
 y=(2j+1)i+2r,\qquad x=y+i,\qquad
 B_r=E_m(x),\quad \sigma_r=Z_m(y-1).
$$

All the tests below use Boolean values. Conjunction is also written as
a product. A subscript $+$ or $-$ refers to the next or previous site,
so $y$ and $x$ shift by two. A prime denotes the next time.

## Which signs are possible?

A bit can remain undecided. At time $j$ keep four permissions per site.
$U,N$ permit 1 and 0 respectively, while $J,R$ permit a drop and a rise
starting there. A permitted event need not occur. Initialize at time one by

$$
 U_r=J_r=\neg E_m(2i+2r),\qquad N_r=R_r=1.
$$

Use the following gates, all read from paired row $m$.

$$
\begin{aligned}
 L_r &= \neg E_m(y-1)\land(\neg Z_m(y-3)\lor Z_m(y-2)),\\
 A_r &= E_m(y)\lor\neg\sigma_r\lor L_r,\qquad Q_r=E_m(x-1),\\
 S_r &= B_+\lor(\neg E_m(y+2)\land\neg Z_m(y)),\\
 O_r &= S_r\lor(\neg E_m(y+2)\land\sigma_+\land\neg E_m(y-i+1)).
\end{aligned}
$$

First propagate $U',N'$ **from left to right**, with both western
boundary values at site 0 set to 1. Suppress the index $r$ at the
current site.

$$
\begin{aligned}
 U' &= \neg B\land(U'_{-}\lor Q\lor L)\land(U\lor A),\\
 N' &= B\lor\big(\neg E_m(y)\land(\sigma\lor\neg Z_m(y-2))\land N\big)
             \lor(\neg Q\land N'_{-}).
\end{aligned}
$$

Then apply the edge tests.

$$
\begin{aligned}
 J' &= U'N'_+O\Big(U\big((J S)\lor (B_+ U_+)\big)
          \lor N A(B_+\lor N_+)\Big),\\
 R' &= N'U'_+(Q_+\lor L_+)(U_+\lor\neg\sigma_+\lor L_+)
                       (\neg Q\lor\neg\sigma_+\lor R).
\end{aligned}
$$

The induction behind the formulas is in [DropStates](DropStates.lean),
[DropCaps](DropCaps.lean) and [DropCapRise](DropCapRise.lean).
For example, $Q=1$ and a new zero force a zero at the old reading.
If a new rise also has $\sigma_+=1$, its right endpoint was already
one. This proves the inheritance test in the last factor of $R'$.
The analogous test for a surviving drop uses $S$ in place of the
weaker $O$ needed at birth. The gate derivations use the ordinary
move equations, including the mixed odd positions.

Here are two consequences for the final permissions.

* **Two scores.** Keep the maximum number of changes permitted up to
  the current site for a word ending in each bit. Allow a constant step
  whenever the next bit is permitted. Allow a changing step only in the
  indicated direction and add one. Omit unreachable states. The larger
  final score bounds $V$ by [score_physical](DropCapMax.lean).
* **Sign conflicts.** Delete edges with neither sign permitted and let
  $s$ be the number left. Between consecutive single-sign edges in this
  list count a conflict if the prescribed signs cannot alternate through
  all intervening two-sign edges. If there are $b$ conflicts then
  $V+b\le s$. In particular, a common endpoint of two conflicts cannot
  pay for both by itself. The [proof](DropCapSign.lean) tracks a one-bit
  penalty for disagreeing with the endpoint predicted by the last single
  sign and any intervening two-sign edges.

## Using different times on neighboring edges

Choose a time $t_r\in[1,T]$ independently for each edge $r$.
Put $t_{a-1}=T$ and return to $T$ after the last edge. At each
space-time site let $M_j(r)$ indicate a rise in $W_j$. A signed
flux $f$ and a nonnegative fee $e$ satisfy

$$
 M_{j+1}(r)+f_j(r+1)\le M_j(r)+f_j(r)+e_j(r).
$$

Here is one concrete choice. A simultaneous rise of $B$ and $\sigma$
can be charged once unless a particular configuration is reachable.
For this test the spatial limit is $\ell=a+n$. Call site $v<\ell$
a trap if, with $y$ evaluated there,

* $Z_m$ is 111 and $E_m$ is 000 on $y-1,y,y+1$,
* $\neg Z_m(y-3)\lor Z_m(y-2)$ holds, and
* $B_{v-1}\lor B_v$ holds and $B_{v+1}=0$.

Let $I_v$ indicate that some trap $w\ge v$ can be reached with
$B_s=\sigma_s=1$ for every $v\le s<w$. Thus $I_\ell=0$ and a trap
is linked to itself. Set $G_r=(B_r\lor B_{r-1})I_r$. Write $w=W_j$
and $c=W_{j+1}$.

$$
\begin{aligned}
 h_r &= (\neg w_r)\sigma_r(c_r\lor G_r),\\
 e_j(r) &= [B\text{ or }\sigma\text{ rises at }r]
       + [B\text{ and }\sigma\text{ rise at }r] I_{r+1},\\
 f_j(r) &= h_r+w_r-c_r .
\end{aligned}
$$

The [local calculation](DropRoute.lean) first gives the inequality
for **drops** with flux $h$. In the exceptional case of a new 01 with
old 00 and both odd flags set, the move equations force the trap.
A backward step along the indicated chain preserves reachability.
The [game specialization](DropRouteGame.lean) uses this observation to
retain the second charge only when this chain is present.
Switching from drops to rises adds the discrete difference of the
site bit, giving the displayed $f$.

The following prices bound $f$ from above and $-f$ from above,
respectively.

$$
 d_j(r)=\neg Q_r,\qquad u_j(r)=(\neg\sigma_r)(\neg B_r).
$$

At site $r$ a change of time from $s$ to $t$ costs

$$
 C_r(s,t)=\sum_{t\le j<s}d_j(r)+\sum_{s\le j<t}u_j(r).
$$

The formula uses empty sums for the opposite direction. Let $b_j(r)$
be any upper bound for $M_j(r)$. Then

$$
\begin{aligned}
 P={}& \sum_{r=a}^{a+n-1}
 \left(C_r(t_{r-1},t_r)+b_{t_r}(r)+\sum_{j=t_r}^{T-1}e_j(r)\right)
       + C_{a+n}(t_{a+n-1},T),\\
 &\boxed{V\le 2P+1.}
\end{aligned}
$$

Indeed at each edge sum the local inequality upwards from its chosen
time. The flux on the common part of two neighboring columns cancels.
The unmatched part is bounded by $C_r$. The outer endpoints have the
same interpretation because the profile begins and ends at $T$.
Finally rises and drops alternate. See [PathFlux](PathFlux.lean),
[PathWidth](PathWidth.lean) and [PathGame](PathGame.lean).

## Computing the price

One may read $W_1,\ldots,W_t$ and use the exact rise indicators there.
Above that budget a [simple test](PathCap.lean) uses only row $m$.
Charge 1 for an unread initial observation. At time $j+1$ charge 1
only when

$$
 \neg B_+\land(\neg Q\lor\sigma\lor\neg Z_m(y-2)).
$$

A second version uses $R$ at all unread times, with smaller vertical
prices. A third counts drops using $J$ and flux $h$. The sharper prices
below also depend only on row $m$.

| Orientation | Down in time | Up in time |
| --- | --- | --- |
| Rises | $(\neg Q) N'(U\lor(\sigma G))$ | $(\neg\sigma)(\neg B) N U'$ |
| Drops | $N\sigma(U'\lor G)$ | $0$ |

For the sharper rise count replace the final $+1$ by
$U_a+N_{a+n}-1$ at time $T$. For drops use $N_a+U_{a+n}-1$.
These follow from the two endpoint identities for a binary word.

To compute the bounds, store a cost for each possible time in the
current column. Initialize by $C_a(T,t)$ at height $t$.

1. Pass one edge at that height, adding its observation price and all
   later fees. Also try passing **two** edges at once from the column
   two sites back. Two consecutive edges have at most one rise, or at
   most one drop. This option costs one plus the later fees on both.
2. In the new column take the minimum over incoming times, including
   vertical prices. One ascending sweep and one descending sweep suffice.
   Read the cost at height $T$ after the final column.

At a single available height with both edge prices equal to 1,
the two-edge option pays 1 instead of 2 before later fees. The proof bounds the terminal prefix plus the
remaining signed flux at each time. The two sweeps preserve that
inequality. The [generic argument](PathPair.lean) is independent of
the game. The [physical bounds](PathTable.lean) specialize it with
the [two orientations](PathBinary.lean). After the gates and suffix
sums are available, the two sweeps take $O(nT)$ work overall.

For any partition of the interval into consecutive edge intervals,
one can use the least of the five bounds on each part, even with
different observation budgets. The sum still bounds $V$ by
[from_cover](PathCover.lean). Choosing zero observations throughout
requires no values of the target word.

## Verification and examples

[The move check](path_check.cpp) builds the three tables for
$(1,a,b)$, $(1,1,a,b)$ and $(1,2,a,b)$ from the legal moves. It uses
no eventual-period shortcut. Here are counts on all $k-2$ internal edges.

| $k$ | Actual $V$ | Two scores | Rise table, unread | Drop table, unread | Simple table through $\max(1,\lfloor k/7\rfloor)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 62 | 12 | 18 | 21 | 18 | 13 |
| 184 | 16 | 20 | 31 | 16 | 17 |
| 277 | 46 | 70 | 77 | 71 | 47 |
| 588 | 63 | 79 | 99 | 73 | 65 |
| 612 | 56 | 68 | 92 | 70 | 57 |

For $5\le k\le612$, this checks 25,468,376 edge updates.
The largest tested $k$ at which the estimate reaches 30% is 62 for
the two scores, the sign-conflict bound and each of the two unread
tables. It is 41 for the simple table with the stated observation
budget and 33 for $V$ itself. A shorter budget can be expensive.
At $k=612$, reading only through $\lfloor k/8\rfloor$ gives 265
for the simple table. The stronger gates with that budget give 70.
No assertion about the last failure outside the sample follows.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror path_check.cpp -o path_check
./path_check 612
```

The output columns are $k,V$, two scores, unread rise and drop bounds,
simple bounds with divisors 7 and 8, the smaller of the two stronger
bounds with divisor 8, saved simultaneous fees, sign offers and
conflicts. For $k\le128$ the program also checks the two sweeps against
all incoming heights at each column. The numerical calculations are
separate from [the 80 audited Lean conclusions](time-paths-axioms.txt).
See [replay instructions](README.md#verification-and-replay).

## What would suffice for an infinite family?

Let $\mathcal F$ be an infinite set of additional integers above 2
such that **every pair** together with $1,2$ forms a good four-set.
All fifteen nonempty subsets of each four-set must be losing.

By [family_by_cover](PathCover.lean) and the [one-third obstruction](third.md),
the following condition suffices for $\mathcal F$. Fix positive integers
$D,M$. For every sufficiently large odd prime $p$ and every $m\ge1$,
find $u\ge1$ and a window with $k=p^{mu+1}\le n^D$ where the combined
bound $C$ satisfies $(3M+1)C<Mn$. One can take $M=3$ to test the 30%
threshold. The missing step is the uniform estimate on those prime
powers. Even proving $\mathcal F$ would leave subsets with three or
more additional heaps outside this argument.

Work by gitfalconhub with Codex and independent agent checks.
This extends the [directed birth and variation argument](drop-keys.md)
and the [paired-row results and credits](earlier-rows.md), including
Ho2ru and UlteriorAI and the problem formalization by Sudharsan Rajendiran.
No priority claim is made.
