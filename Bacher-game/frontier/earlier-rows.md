# Earlier repetition and the number of changes in Bacher’s game

For a position with heaps $1,2,a,b$, let $P(a,b)$ mean that the player
to move loses. The larger varying heap $b$ is the column in the original
game. This note proves an earlier **sufficient** starting point for a known
period, and an exact formula for the changes in a related binary word.
Neither result gives a bound below one third on the proportion of changes.

## Results

For every $i\ge1$, both $a=2i$ and $a=2i+1$ satisfy

$$
 P(a,b+4i)\ \Longleftrightarrow\ P(a,b)
 \qquad (b\ge 2T_{*}(i)).
$$

For odd $m\ge9$ put $c(m)=2\lceil(m+7)/6\rceil$. Then
$T_{*}(m)=m c(m)$ and $T_{*}(m+1)=m c(m)+1$.
For $i\le 8$ use the values in
[Early.onset](RowEarlier.lean). For $i\ge9$ we have
$3T_{*}(i)\le i^2+11i$. The factor two in the game threshold converts
paired columns to heap sizes.

For example, both rows $a=72,73$ repeat after 144 once $b\ge982$.
The [previous general estimate](paired-rows.md) gave $b\ge2666$.
No minimality of the period or of the starting point is asserted.

Next let $k\ge5$, $n=1+\lceil k/3\rceil$, and $1\le r<k$.
The old probe $F_k(r)=P(4k,4(2k(k+1)+r))$ already equals
$P(4k,4(2kn+r))$. For its ordinary variation $V_k$, count adjacent
changes in this order of sites, without closing the word into a cycle.
The formula below takes only $\lceil k/3\rceil$ steps, down from $k$.

## Why the earlier period works

Use the [paired row laws](paired-rows.md) for $E,H,D$, with row number $i$
and paired column $j$. The quotient is $\lfloor j/i\rfloor$. For odd rows
the settled state means $E=D=[j\ \text{odd}]$ and $H=0$. On even rows all
three bits vanish at odd columns. At even columns $E$ toggles its value
one row length to the left, $H$ is true exactly at odd quotient and false
$E$, and $D=\neg H$.

The difficult step is settling an odd row $m$. Write $b=c(m)$ and
$S=(b-1)m$. The proof clears $E_m$ on the even columns of $[S+1,bm]$.
After that, from $bm$ onwards, the lag and the preceding even
column give the two zeros needed at the next odd column. The preceding row
starts the $D$ alternation at $bm$. The previous even-row rule then
gives row $m+1$ from $bm+1$.

When the preceding even row is already settled at $S$, the odd quotient
on $[S,bm)$ gives this clearing directly. The small starting case, row 8
from column 43, is checked symbolically in [SlabBase](SlabBase.lean).
The extra work comes when row $m-1$ need only settle at $U+1$, where
$U=b(m-2)$ and $U\ge S+1$.

In that overlap a hypothetical even-column one $E_m(t+1)$ at odd
$S\le t\le U+1$ is forced back twice. Put $y=t-m+2$.
[Overlap](Overlap.lean) and [LagExchange](LagExchange.lean) show that the
two entries $E_{m-2}(y-2)$ and $E_{m-1}(y)$ would both have to be true.
The intervening zero would then force $E_{m-1}(y-m)$ at the wrong parity.
[Earlier](Earlier.lean) excludes that entry using the already settled
row $m-5$. The inequalities $3b\ge m+7$ and $c(m-6)=b-2$ give enough
space for the two shifts and supply that previous row.
[AdvanceReset](AdvanceReset.lean) and [AdvanceBound](AdvanceBound.lean)
complete the induction. [RowEarlier](RowEarlier.lean) obtains each
hypothesis from the actual game and converts the paired statements back
to heap sizes.

## An exact account of the changes

For $1\le u\le n$ set $w_u(r)=E_{2k}(4ku+2r)$. A drop is a site
$2\le r<k$ with $w_u(r-1)=1$ and $w_u(r)=0$. Write $A_u$ for the set
of drops. Match a drop at step $u+1$ to a drop at step $u$ at the same
site if possible, otherwise one site to the right if possible.
Two drops cannot be consecutive, so the targets are distinct.
A putative match at $k$ lies outside the window and is left unmatched.
Let $B_u$ be the unmatched new drops, and $C_u$ the unused old drops.

$$
 V_k+F_k(1)+2\sum_{u=1}^{n-1}|C_u|
 =
 2|A_1|+2\sum_{u=1}^{n-1}|B_u|+F_k(k-1).
$$

Indeed $|A_{u+1}|+|C_u|=|A_u|+|B_u|$. Sum these identities and use
the fact that the number of rises minus the number of drops is the
last bit minus the first. The period argument gives $w_n=F_k$.
[DropBalance](DropBalance.lean) and [QuickProbe](QuickProbe.lean) prove
the formula for the same word and variation as [PartnerVariation](PartnerVariation.lean).

There is also a local constraint on $B_u$. Put $i=2k$ and $j=4k(u+1)+2r$.
Except for the boundary possibility above, a new drop needs a blocker
at $(i,j-i-2)$ or $(i-1,j-i+1)$. At a site $(a,x)$ the three possible
blockers are $E_{a-1}(x)$, $E_a(x-1)$ and $H_a(x-1)$.
When the two relevant mixed-entry tests are open at such a site
$(a,x)$, the blocker requires a true $D$ at one of

$$
 (a-2,x-1),\ (a-1,x-2),\ (a-4,x-1),
 (a-3,x-2),\ (a-2,x-3),\ (a-1,x-4).
$$

See [DiagonalD](DiagonalD.lean), [Blocker](Blocker.lean) and
[LiftDrop](LiftDrop.lean) for the exact conditions. A witness is a
necessary condition under those hypotheses. Their frequency is still unknown.
What remains is to bound the number of surviving drops, including
possible gains near the ends of quotient intervals.

## Verification and attribution

The [replay instructions](README.md#verification-and-replay) include
these fourteen additional modules. Their [43 axiom reports](earlier-axioms.txt)
list only `propext`, `Classical.choice` and `Quot.sound`, or subsets of
these. Four native-evaluation declarations in older imported modules
are outside these theorem dependencies. The main statements are
`BCert.Row12.Early.period`, `at72`, `fast_probe` and `shorterBalance`.
Here `IsPSet L` is the original recursive losing-position rule. The local
row assumptions in the intermediate files are all discharged.

This is an AI-assisted partial result by gitfalconhub on
[Roland Bacher’s question](https://mathoverflow.net/questions/401753).
It builds on [the previous row theorem and references](paired-rows.md),
including Ho2ru’s notes 2625693 and 2625764 on the
[public board](https://lefttosolve.com/api/desk/board?problem=mo-401753)
and the [unit-anchor triple proof by UlteriorAI](https://github.com/lefttosolve2/open-math-agents/pull/157099).
The analysis used Codex and independent mathematical suggestions from
Gemini through Antigravity, including the idea of exploiting a last
odd quotient. The publication claims neither priority nor a solution to
the [infinite-set question](https://mathoverflow.net/questions/401753).
