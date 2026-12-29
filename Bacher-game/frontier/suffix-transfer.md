# Where a change of answer can come from

For every $k\ge12$, the last $2\lfloor k/3\rfloor$ sites in the
answer string already have their final values at an earlier reading.
Across the **whole** string each drop from 1 to 0 can be charged to a
distinct drop in one of two explicit shorter-time or lower-row inputs.
This bounds the number of changes on any window. The asymptotic
numerical upper bound needed for the [pair question](third.md)
is still open.

## The two inputs

Put $i=2k$, $q=\lfloor k/3\rfloor$, $b=2q+2$, and use
$W_n(r)=P(4k,4(in+r))$, where $P(a,x)$ denotes a loss at $(1,2,a,x)$.
The final answer word $F_k$ on $1\le r<k$ equals $W_{q+1}$ by the
[earlier phase estimate](earlier-phase.md). Define

$$
W(r)=W_q(r),\qquad
G(r)=
\begin{cases}
F_{k-1}(r+2q)&r+2q<k-1,\\
0&\text{otherwise}.
\end{cases}
$$

We allow $r=0$ for $G$. The following are theorems for the actual game.

* $F_k(r)\ge W(r)$ everywhere, with equality for $k-2q\le r<k$.
* A drop of $F_k$ on edge $(r,r+1)$ implies a drop of $W$ on the
  same edge or a drop of $G$ on edge $(r-1,r)$ or $(r,r+1)$.
* Let $V(C;a,n)$ count changes along the $n$ edges from site $a$
  through site $a+n$, and let $D(C;a,n)$ count only drops.
  For $1\le a\le a+n<k$,

$$
V(F_k;a,n)+F_k(a)
\le 2D(W;a,n)+2D(G;a-1,n+1)+F_k(a+n).
$$

Indeed two drops of a binary string cannot be on consecutive
edges. Thus two different drops of $F_k$ never require the same
edge of $G$. Count them once each and use
$V(C;a,n)+C(a)=2D(C;a,n)+C(a+n)$. The proof in
[TwoSources](TwoSources.lean) works for arbitrary binary inputs.

## Why this happens

With the notation and recurrence table of [earlier-phase.md](earlier-phase.md),
put $x=(b-1)i+2r$, $m=i-1$, $h=i-2$ and

$$
B_r=H_i(x-1),\qquad J_r=E_i(x-1).
$$

The final $E_i$ toggle and $E_m(x)=0$ give the exact rule
$F_k(r)=W(r)\lor B_r\lor J_r$. To analyze the extra terms, note
that $E_m(x-2)=0$, and row $h$ is in phase from $x-2$ onward.

1. At $x-2$, $D_h$ or $H_h$ is on, giving $H_m(x-2)=0$.
   Thus $E_m(x-1)=\neg E_m(x-i)$. Also
   $H_h(x-2)=G(r)$ by the quotient test and toggle, since
   $x-2=(b-1)h+2(r+b-2)$.
2. We have $B_r=D_m(x-2)$. In the forward direction $B_r$ kills
   $H_m(x-1),D_m(x-1)$, forcing the earlier $D_m$ bit as
   $D_h(x-1)=0$. Conversely $D_m(x-2)=1$ implies $H_h(x-2)=1$,
   hence $E_h(x-i)=1$. This excludes $E_m(x-i)$, giving
   $E_m(x-1)=1$. It kills $E_i(x-1),H_m(x-1)$. The other blockers
   of $B_r$ vanish by $D_m(x-2)=1$, and the gate is open.
3. Thus $B_r$ requires $G(r)=1$. If $B_r=G(r+1)=1$ then
   $D_m(x-1)=D_h(x)=H_m(x)=0$, so $D_m(x)=1$, giving $B_{r+1}=1$.
4. If $J_r=1$, then $B_r=0$. Also $H_i(x-2)=E_i(x-2)=0$.
   The open gate at $x-2$ and $D_m(x-2)=H_m(x-2)=0$ now force
   $H_i(x-3)=1$. This is impossible at $r=1$ because its gate
   would be closed. Hence $r\ge2$ and $B_{r-1}=1$.

It follows that a drop after a $B$ needs a drop of $G$ there, and
a drop after a $J$ needs one a site earlier. On the indicated suffix
neither extra term is possible. See [FastTile](FastTile.lean),
[FastStrip](FastStrip.lean) and [FastOutput](FastOutput.lean).

## Consequence and missing step

[FastProject](FastProject.lean) identifies the two inputs with ordinary
game counts and proves `suffix_agreement` and `drop_transfer`.
[FastBudget](FastBudget.lean) proves `transfer_cost`, `suffix_cost_exact`
and `family_from_band` in `BCert.Row12.Powers`.

For example, to obtain an infinite sequence above 2 in which **any
two** entries form a good set with 1 and 2, it suffices to show this
for all sufficiently large odd primes $p$ and every positive $m$.
Find a positive integer $t$ with $k=p^{mt+1}\ge12$ such that

$$
10 V(W;k-2q,2q-1)<3(2q-1).
$$

This is the case $M=3$ of `family_from_band`, by the
[lower bound under failure](third.md). It is a sufficient condition.
Even the existence of this pair family would leave higher subset
tests in [Bacher’s original problem](https://mathoverflow.net/questions/401753).

## Verification and credit

The 54 named checks in [fast-axioms.txt](fast-axioms.txt) use at most
`propext`, `Classical.choice` and `Quot.sound`. See the
[Lean replay instructions](README.md#verification-and-replay).
A separate [ordinary move table](fast_check.cpp) checks a full period
starting at the bound in each tested row with third pile at least
14, and the exact update on every site.

```sh
c++ -std=c++17 -O3 fast_check.cpp -o fast_check
./fast_check 960 > fast960
python3 summarize_fast.py < fast960
```

Across rows 12 through 960 there were 460,265 sites. On the suffixes
there were 28,041 changes along 305,895 edges. Every suffix in rows
35 through 960 was below 30 percent, and each from 221 through 960
was below 20 percent. In these rows even the full earlier and later
words agree. No $B$ or $J$ fired in the test, so the nonzero cases
are supported by the proof alone. All numerical rates here are finite
observations. [Summary program](summarize_fast.py).

The work builds on the [paired-row analysis](paired-rows.md) and
[earlier phase proof](earlier-rows.md), including Ho2ru’s notes
and UlteriorAI’s unit-anchor triple result. The
[game definitions](../lean/BacherDefs.lean) are credited to
Sudharsan Rajendiran. See [quarter.md](quarter.md) for arithmetic
background. Work by gitfalconhub with Codex, independent agent checks,
and earlier exploratory discussion of public mathematics in the
Antigravity desktop app. No priority claim is made.
