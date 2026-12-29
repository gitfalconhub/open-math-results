# A common bound on the last update in Bacher's game

For the position $(1,2,a,b)$ let $P(a,b)$ be the losing bit.
For $k\ge12$, let $q=\lfloor k/3\rfloor$, $T=1+\lceil k/3\rceil$ and

$$
 W_s(r)=P(4k,4(2ks+r)),\qquad F_k=W_T,\qquad W=W_q.
$$

Use $V$ for the number of changes between consecutive sites from 1
to $k-1$, with no wraparound. For **every** such $k$ the following
inequality holds.

$$
 \boxed{\quad V(F_k)\ \le\ V(W)+4+2\left\lfloor {k\over12}\right\rfloor.\quad}
$$

For $k\ge26$ this holds on every subinterval, with both variations
restricted to that same interval. A second bound below uses only
the earlier sample and a few previous final words. This completes
the three residue classes for the last update. The inequality
does not bound $V(W)$ itself.

The [earlier period](earlier-phase.md) identifies $F_k$ with the
sample at time $q+1$. For multiples of three the [single-interval
bound](opening-bound.md) gives an increase of at most two. For
$k=3q+1\ge16$ the [isolated-drop analysis](isolated-drop.md)
gives an increase of at most $2+2\lfloor(k+2)/12\rfloor$.
For smaller indices the disjoint-triple bound suffices.
Here we address $k=3q+2\ge26$.

## The three-row test, with a fourth row for a possible exception

For $k=3q+2$ define

$$
 G_s=F_{k-1}(2q+s),\qquad A_s=F_{k-2}(q+s-1),\qquad U_s=F_{k-3}(q+s).
$$

Count the indices $8\le j<q$ satisfying

$$
 G_{j-1}G_j=00,\qquad A_{j-2}A_{j-1}A_j=010,\qquad F_{k-3}(j-4)=1.
$$

Call their number $M$. The exceptional test is true precisely
when some $x$ with $2\le x\le q+1$ satisfies

$$
 U_{x-2}U_{x-1}U_x=010,\qquad U_x=\cdots=U_{2q-2}=0,\qquad F_{k-4}(x-2)=1.
$$

Site zero, when needed, uses the same game formula. If the
exceptional test **fails**, the increase in variation on any
interval is at most

$$
 \min\{4+2\lfloor k/12\rfloor,\ 6+2M\}.
$$

If the test passes, retain the common bound. No frequency assumption
on the exceptional test enters the proof.

## Counting the starts

Use [paired rows](paired-rows.md) and the [last update](suffix-transfer.md).
Let $i=2k=3p+4$, $p=2q$, and use $m,h,a,g,c,d$ for rows $i-1$
through $i-6$ in that order. Put

$$
\begin{aligned}
 x_s&=ip+2s, & y_s&=x_s-i,\\
 X_s&=x_s-2i+4, & Y_s&=X_s-h,\\
 P_s&=E_m(x_s), & B_s&=H_i(x_s+i-1),\\
 C_s&=E_a(y_s+2), & Q_s&=E_c(y_s),\\
 T_s&=E_h(X_s), & v_s&=D_c(Y_s).
\end{aligned}
$$

Here $B$ is the mixed bit, $P_s$ an auxiliary signal, and $T_s$
a bit in an earlier sample. A start is a one of $B$ preceded by a
zero, counting a one at site 1 as a start. The [overlay lemma](RunOverlay.lean)
bounds the increase in variation on any interval by twice the total
number of starts. All starts lie in $[1,q]$. Each start at $s\ge5$
needs $G_{s-2}G_{s-1}G_s=001$ and $P_{s-1}=1$.
In particular gaps ending at such a start have length at least three.

The row $c=3p-1$ is exactly the earlier odd row in the
[isolated-drop proof](isolated-drop.md). Since
$y_s=pc+2(p+s-2)$, its start restriction makes the $Q$ ones a
prefix. If $Q_6=1$, following this prefix back through site zero
and then following the earlier row to its first one in that run
gives the exceptional test. See [NearGrid](NearGrid.lean).

### At most one short gap starting inside the prefix

For $5\le s\le q$, [NearBand](NearBand.lean) and
[NearPlace](NearPlace.lean) give the necessary parity rules from
five-column windows. [NearLag](NearLag.lean), [NearCopy](NearCopy.lean)
and [NearStart](NearStart.lean) give

* $C_s=1$ implies $G_s=G_{s-1}$.
* A start at $s$ implies $T_s=1$.
* $P_s=1$ implies $E_m(X_s-2)=1$.

A key offset is $X_s+1-c=X_s+2-g=Y_s+4=Y_{s+2}$.
At $s\ge3$, $Q_s=1$ excludes $E_c(X_s+1)$ and the other
three possible blockers of that entry are zero. Therefore
$E_c(Y_s+4)=1$ and the toggle in $g$ gives $E_g(X_s+2)=1$.
See [NearDeep](NearDeep.lean).

For $5\le t\le q$, $Q_{t-2}=1$ thus forces $E_d(Y_t)=0$.
The intermediate site $Y_t=(p-1)d+2(t-4)$ is in the projection
for the smaller word $F_{k-3}$. The local lemma `Tile.noDiagonal`
shows that $D_d(Y_t-1)=0$, even if there is an adjacent extension
in that smaller word. With the gate in $c$ closed, this gives

$$
 D_c(Y_t-1)=1-v_{t-1},\qquad v_t\le v_{t-1}.
$$

Thus the signal $v$ can fall only once in this range. This is
the cancellation in [NearTrace](NearTrace.lean).

Suppose $s,s+3$ are starts, $s\ge5$, and $Q_s=1$. The start
conditions give $E_h(X_s)=E_m(X_s+2)=1$. The intermediate
ordinary zero in $m$ must use its lag $E_m(Y_s)=1$.
The zero at $X_s+2$ in $h$ also needs its lag because
$E_g(X_s+2)=1$ excludes its northern blocker $E_a(X_s+2)$.
Therefore $E_h(Y_{s+1})=1$. Transporting the diagonal bits
through the two closed rows $g,a$ gives

$$
 v_{s-1}=0,\qquad s\ge7\ \Longrightarrow\ v_{s-3}=1.
$$

A second such gap beginning at $t\ge s+3$ would require
$v_{t-3}=1$ after $v_{s-1}=0$. This proves the one-exception
rule, including a gap that crosses out of the prefix.
See [NearBlock](NearBlock.lean) and [NearTight](NearTight.lean).

### Four sites per selected witness after the prefix

After $Q$ has become zero, take two starts $r<t$ with $r\ge5$.
The second requires $P_{t-1}=1$, and $P_r=0$ by vertical exclusion.
Tracing the run of $P$ ones left to its start gives a one of $C$.
Following $C$ back to its own start $j$ gives
$r+2\le j<t$ and $G_{j-1}=G_j=0$, by copying $G$.
The earlier ordinary entry at $X_j$ has to be one, forcing
$H_a(X_j-2)=1$ and $E_c(Y_j)=1$. The latter implies
$F_{k-3}(j-4)=1$ by exclusion and the smaller row's final toggle.
The three earlier $A$ bits are `010`, using two toggles to
identify $A_j=E_g(y_j+2)$ throughout the required range.
See [NearMark](NearMark.lean), [NearSpot](NearSpot.lean)
and [NearSeek](NearSeek.lean).

Two successive selected sites $j,u$ have an intervening start
in $[j+1,u-2]$. If there were no one of $A$ strictly between
$j$ and $u-2$, the later mixed entry could be propagated backwards
along the zeros and $C$ forwards. Copying would then make $G$
zero at the intervening start. Hence $u-j\ge4$. This is the
argument of [NearReturn](NearReturn.lean) and [NearSpace](NearSpace.lean).

### Endpoints and the combined bound

On any interval of $n$ sites inside $[5,q]$ the number of starts
is at most $\lfloor(n+5)/4\rfloor$. Indeed, up to the first
start outside the prefix all gaps cost four sites with at most
one shortfall of one. From that start onward the selected sites
are four apart. The first is at least two sites after that start
and the last strictly precedes the last charged start. Thus we
lose at most one more site. This argument is formalized in
[RunPieces](RunPieces.lean) and [PrefixCost](PrefixCost.lean).

The first five sites contain at most two starts. The interval
$[6,q]$ gives at most $\lfloor q/4\rfloor$ more, or at most
$1+M$ more when $Q_6=0$. This proves both bounds by
[NearCount](NearCount.lean) and [NearGame](NearGame.lean).

## Verification and limits

[AllPrices](AllPrices.lean) proves `last_step`, `price_cap` and
`uniform_total` against the game definitions. Its theorem
`family_from_earlier` combines the finer price with the previous
[one-third criterion](third.md). Specifically, let $C_k$ be
`lastPrice`, using twice the isolated-test indicator for $k=3q$,
the earlier three-row estimate for $k=3q+1$ and the test above
for $k=3q+2$. For fixed natural numbers $D,M$, suppose that for
every sufficiently large odd prime $p$ and every $m>0$, there
are $t>0$, $k=p^{mt+1}\ge26$ and a window $[a,a+n]\subseteq[1,k-1]$
with $k\le n^D$ such that

$$
 (3M+1)\left(V(W;[a,a+n])+C_k\right)<Mn.
$$

Then there is an infinite sequence of additions above 2, every two
of which work together with 1 and 2 for all 15 nonempty subsets.
The hypothesis remains open. The original question about all
higher subsets is separate.

See the [77 axiom reports](price-axioms.txt) and
[Lean replay instructions](README.md#verification-and-replay).
The reports use only `propext`, `Classical.choice` and `Quot.sound`
or subsets of them. The separate [finite checks](all_prices.py)
use [ordinary legal moves](fast_check.cpp).

```sh
c++ -std=c++17 -O3 fast_check.cpp -o fast_check
./fast_check 960 > fast960
python3 all_prices.py < fast960
python3 all_prices.py --packing
```

For $26\le k\le960$ the script checks the maximum excess
over all contiguous intervals by a linear scan of edge differences.
The maximum price was 16. For the 312 rows with remainder two,
none passed the exceptional test, 228 had $M=0$, and the largest
$M$ was 5. Across all classes the estimated $V(W)+C_k$ was strictly
below 30 percent of the number of full-word edges from 63 through
960 and below 20 percent from 270 through 960. In the direct table
$W=F_k$ throughout this range. These numbers do not demonstrate
the infinite hypothesis.

The packing check enumerates the candidate start lists and prefix
cuts for $8\le q\le22$. It filters by the short-gap and selected-site
rules and checks every remaining count. It accepted 402,605 cases
and rejected 80,266. Of the accepted cases, 5,251 attained the
integer cap. This tests the counting lemma, without asserting
realizability in the game.

Work by gitfalconhub with Codex and independent agent analysis.
Earlier exploratory discussion used the Antigravity desktop app.
The [paired-row background](paired-rows.md) credits Ho2ru and
UlteriorAI. [Game definitions](../lean/BacherDefs.lean) are
credited to Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the original problem. No priority claim is made.
