# Counting changes through every update of a row

Let $P(a,b)$ be the losing bit for $(1,2,a,b)$. Use any $k\ge5$,
$T=1+\lceil k/3\rceil$ and any interval $[a,b]\subseteq[1,k-1]$.
Write

$$
 W_j(r)=P(4k,4(2kj+r)),\qquad F=W_T .
$$

On this interval $U$ counts $01$ edges, and $V$ counts changes in
either direction. There is no edge joining the endpoints. Always
$V(w)+w(b)=2U(w)+w(a)$.

**Result.** Every increase in the number of $01$ edges can be
accounted for by two kinds of downward switches in a single earlier
row, together with a boundary bit at each end. This applies over
any number of updates. A second version expresses the switches
using even-row information as well. The directional test retains
losses and the exact two boundary terms. The following formulas
are sufficient for reproducing it.

## Two projected words in the preceding row

Use $E_i(s)=P(2i,2s)$, $H_i(s)=P(2i,2s+1)$,
$D_i(s)=P(2i+1,2s+1)$ and $Z_i=D_i\lor H_i$.
The [paired rules](paired-rows.md) give their recurrences.
For one update $1\le j<T$ use
$i=2k,\ m=i-1,\ h=i-2,\ y=(2j+1)i+2r,\ x=y+i$.
At site $r$ write

$$
 A=W_j(r),\quad C=W_{j+1}(r),\quad B=E_m(x),\quad
 \sigma=Z_m(y-1).
$$

Use $'$ for the value at $r+1$ and $B_-$ for $E_m(x-2)$.
For example $B_-$ is defined at $r=1$ as well. Define the endpoint bit

$$
 K=[\neg C\land\neg B\land(A\lor\neg\sigma\lor B_-)].
$$

Let $R=\neg A\land A'$ be an old rise. For each edge set $I=1$
precisely if $B'=0$ and at least one of these tests passes.

* $B=1$.
* $\sigma=1,\ B_-=0$ and $R$.
* $\sigma=1,\ \sigma'=0,\ A'=0$ and either $A=B_-=0$ or
  $Z_m(y)=E_m(y+2)=0$.

The test uses $A$ and the earlier row only. Write $g_j$ for the
number of edges with $I=1,R=0$, and $\ell_j$ for the number with
$I=0,R=1$. An extra charge therefore requires $B$ or $\sigma$
to fall. If both fall on the same edge the charge is at most one.

For $1\le t\le u\le T$,

$$
\boxed{\quad
 U(W_u)+\sum_{t\le j<u}\big(\ell_j+K_j(b)\big)
 \le U(W_t)+\sum_{t\le j<u}\big(g_j+K_j(a)\big).\quad}
$$

There is an exact equality if one adds a nonnegative count of
unused opportunities to the left. In particular there is no fixed
unit added for every update. The result includes $a=b$ and $t=u$.

### Why the local inequality holds

The local statement is
$[\neg C\land C']+K'\le I+K$.
The two terms on the left cannot both be one.
Assume a unit on the left and $K=0$. Then $B'=0$.
If $B=1$ the first test works.

If $C=1$, the unit must be $K'$. A one at $x$ kills
$E_i(x+1)$. Hence $E_i(y+2)=1$ is required to block $C'$.
This kills $A'$ and $E_m(y+2)$. Since $B=0$, $K'$ now
requires $\sigma'=0$. The open mixed rule forces $H_i(y)=1$,
so $Z_m(y)=0$. Three consecutive projected zeros are impossible
by [the odd-pair rule](Precursor.lean). Thus $\sigma=1$.
This is the third test.

Otherwise $C=B=0$ and $K=0$ require $A=B_-=0,\ \sigma=1$.
The second test works when $A'=1$ and the third works when
$A'=\sigma'=0$. In the remaining case $A'=0,\ \sigma'=1$
we must have $K'=0$ and $C'=1$. We exclude this last possibility.

* $E_i(y+1)=1$ is forced. Indeed if zero, then $C'=1$ kills
  $E_i(x+1)$, so its only remaining blocker is $E_m(x+1)$.
  That kills its lag $E_m(y+2)$. With $H_i(y+1)=0$, the ordinary
  rule would give $E_i(y+2)=1$, contradicting $C'=1$.
* Consequently $Z_m(y)=1$. Otherwise the open mixed rule would give
  $E_i(y)\lor H_i(y)$, killing $E_i(y+1)$. This leaves a projected
  triple $111$ at $y-1,y,y+1$.
* This triple kills $E_m(y)$, since that bit would kill the first
  two mixed entries and leave two consecutive $D_m$ ones. If
  $r+j+1\ge k$, the last two mixed gates are closed and the same
  contradiction arises directly.
* For $r+j+1<k$ both mixed gates at $x-2,x-1$ in row $m$ are
  closed. Now $C=B=E_i(y)=0$ forces $E_i(x-1)=1$, killing
  $E_m(x-1)$. As $E_m(y+1)=0$, the northern ordinary rule for
  $B$ forces $E_h(x)=1$. That kills $E_h(x-1)$. Thus at
  $E_m(x-1)$ the north, west, lag and mixed blockers all vanish,
  contradicting the zero there.

The [seam arithmetic](GapDomain.lean), [triple argument](GapTriple.lean),
[entry and exit tests](GapPhase.lean) and [signed edge law](GapDescent.lean)
cover the whole stated range. The edge law telescopes first over
sites and then over updates in [GapLedger](GapLedger.lean).

### Two refinements

There is an independently proved alternative in
[GapFilter](GapFilter.lean) and [GapEdge](GapEdge.lean). It uses the
three entries at $y-1,y,y+1$ without requiring the odd-pair rule.
The two accountings may be selected afresh **per update**, using
the same choice throughout that update's interval. Lean's
[account](GapGame.lean) uses `true` for the directional test above.
[GapBound](GapBound.lean) gives the exact identity, the bound on
the physical word and the sufficient condition for the pair target.

A further [union estimate](GapOnly.lean) replaces the $B$ drop by
a rise or a projected fall. Write

$$
 J=E_h(x)\lor E_m(y+1),\qquad
 \tau=[\lfloor (x-1)/m\rfloor\text{ even}]\lor Z_h(x-1).
$$

Replace $K$ by $K\lor(B\land\neg\tau)$ and $I$ by the union of
$R$, a rise of $J$, a drop of $\sigma$ and a drop of $\tau$.
The same inequality holds. When $B'=1$ and $\tau'=0$, the
[no-three-zeros argument](GapProjection.lean) forces $\tau=1$.
When $B=1,\ B'=0$ and $\tau=\tau'=1$, the northern recurrence
forces a $J$ rise. See [the local union proof](GapUnion.lean).

Both projected terms have a role. The two intervals below have a
rise in $C$, no rise of $A$ or $J$, and zero incoming boundary bit.

| $k$ | $j$ | Sites | $A$ | $C$ | $J$ | $\sigma$ | $\tau$ |
|---|---|---|---|---|---|---|---|
| 10 | 1 | 1–3 | 100 | 101 | 110 | 110 | 111 |
| 68 | 3 | 64–66 | 110 | 101 | 100 | 000 | 100 |

## Verification and scope

The [39 named Lean checks](gap-axioms.txt) use only `propext`,
`Classical.choice` and `Quot.sound` or subsets thereof.
See the [replay instructions](README.md#verification-and-replay).
The [legal-move check](gap_check.cpp) constructs the four-pile
table from moves, independently of the paired rules.

```sh
c++ -std=c++17 -O3 gap_check.cpp -o gap_check
./gap_check 256
./gap_check 416
```

For $5\le k\le416$ the second run checked
29,046 updates, 7,998,751 individual edges and both examples.
On the full window, for each update take the smaller of the two
signed estimates, omitting unused opportunities. More precisely
let $d_j$ be the minimum over the two schemes of

$$
 \#\{\text{eligible edges}\}-U(A)+K_j(a)-K_j(b),
$$

where $K$ is the corresponding endpoint bit and the eligible
edges are those passing `possible` or `allowed`, respectively.
For $t=\lfloor k/7\rfloor$ put

$$
 L=2\left(U(W_t)+\sum_{t\le j<T}d_j\right)+1.
$$

Then $V(F)\le L$ by the proof. The independent run found
$10L<3(k-2)$ for **all $34\le k\le416$**. On $128\le k\le416$
the largest $L/(k-2)$ rounded upward to a basis point was
19.11%. Changing the starting time to $\lfloor k/8\rfloor$
does not preserve the 30% test in this range. This is a limitation
of the estimate with that choice of reading. These finite
observations are separate from the Lean proofs.

What remains is to bound the cumulative charges on sufficiently
many large rows. The [near-third condition](third.md) would then
supply a route to the infinite pair target. Neither that target nor
the original all-subsets problem is proved here.

Work by gitfalconhub with Codex and independent agent analysis.
The [paired-row background](paired-rows.md) credits Ho2ru and
UlteriorAI. The [game definitions](../lean/BacherDefs.lean) are
credited to Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the problem. No priority claim is made.
