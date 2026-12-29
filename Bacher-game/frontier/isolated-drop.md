# An isolated drop and a bound from three earlier rows

These results bound the **last update** of the binary answers in
[Bacher's game](https://mathoverflow.net/questions/401753).
They are partial results. They still require a bound for the earlier
word to control the full variation.

Write $P(a,b)$ for the losing bit of $(1,2,a,b)$. Set
$q=\lfloor k/3\rfloor$ and $T_k=1+\lceil k/3\rceil$. Use

$$
 W_s(r)=P(4k,4(2ks+r)),\qquad F_k(r)=W_{T_k}(r).
$$

The word of interest uses sites $1,\ldots,k-1$. At other arguments
we use the same formula, in particular for site zero. Put $W=W_q$.
Write $V(f;[a,b])$ for the number of changes on the $b-a$ interior
edges, with no cyclic edge. The previous [transfer](suffix-transfer.md)
and [opening bound](opening-bound.md) apply to all $k\ge12$.
In particular the only possible differences between $W$ and $F_k$
are additions of ones on the first $\ell=k-2q-2$ sites.

## Multiples of three

For $k=3q\ge15$, read
$A(j)=F_{k-1}(q+j)$ for $0\le j\le q+1$. Find the **last** occurrence
of `10` in this word. The test fails if there is none. Otherwise
let $x$ be the position of its zero. Require all three conditions

$$
 x\ge2,\qquad A(x-2)=0,\qquad F_{k-2}(x-2)=1.
$$

Write $I=1$ if the test passes and $I=0$ otherwise. On every interval
of sites,

$$
 V(F_k)\le V(W)+2I.
$$

When $I=0$ the words agree at every site. Passing the test is only
necessary for an extra fill. It does not predict one.

## One above a multiple of three

For $k=3q+1\ge16$, set $\ell=q-1$. Read

$$
 G(j)=F_{k-1}(2q+j),\quad A(j)=F_{k-2}(q+j),\quad T(j)=F_{k-3}(j).
$$

For the following count only indices inside the words are needed.
Let $M$ count the sites $4\le j\le \ell$ with

$$
 G(j-1)G(j)=00,\qquad A(j-2)A(j-1)A(j)=010,\qquad T(j-2)=1.
$$

Define

$$
 R=1+\min\left\{\left\lfloor\frac{q+1}{4}\right\rfloor,
                  1+M,
                  \left\lfloor\frac{V(A;[3,\ell])+6}{4}\right\rfloor\right\}.
$$

On **every** interval of sites,

$$
 V(F_k)\le V(W)+2R\le V(W)+2+2\left\lfloor\frac{k+2}{12}\right\rfloor.
$$

The first term inside the minimum pays once per four available sites,
improving the previous disjoint-triple estimate in this residue class.
The other two terms can be smaller if the words have few isolated
ones or change infrequently.

## Proof guide

The Lean proof starts from `IsPSet L` for the game. Here is the
combinatorial argument, with links to the detailed local rules.
Use the [paired-row notation](paired-rows.md)

$$
 E_m(u)=P(2m,2u),\quad H_m(u)=P(2m,2u+1),\quad D_m(u)=P(2m+1,2u+1).
$$

For $i=2k$, write $u=(2q+1)i+2r$ and $B(r)=H_i(u-1)$.
The last update sets $F_k=W\lor B\lor J$, where $J(r)=E_i(u-1)$
can occur only at $r\ge2$ with $B(r-1)=1$. Hence adjoining $J$
cannot start another run of ones. Intersecting any interval with
the resulting runs and taking the union with $W$ adds at most two
changes per run of $B$. See [RunOverlay](RunOverlay.lean).
Also $B$ vanishes after site $\ell$.

### Where a new run can come from

Both arguments use the same earlier odd row $m=3p-1$ with $p=2q$.
Write $S=(p-1)m$ and put

$$
 C_j=E_m(pm+2j),\quad
 A_j=E_{m-1}(pm+2j),\quad T_j=E_{m-3}((m-3)p+2j).
$$

Here $A$ is exactly the translated word in the applicable statement
above. $T$ is $F_{k-2}$ for $3\mid k$ and $F_{k-3}$ for $k=3q+1$.
These equalities use the [earlier phase](earlier-phase.md).

The bits $C_0,C_1$ vanish. A start $C_{j-1}=0,C_j=1$ with
$2\le j$ and $2j<m$ forces all of

$$
 2j\le p+2,\quad A_{j-2}A_{j-1}A_j=010,\quad
 T_{j-2}=1,\quad H_m(S+2j-3)=1.
$$

Indeed $C_j$ excludes its immediate western neighbor. Its lag at
$S+2j-1$ must then be one, since the preceding $C$ is zero and
the remaining blockers vanish. With $t=S+2j-2$ this forces
$E_{m-1}(t-1)=1$, $E_{m-1}(t+1)=0$ and $H_m(t-1)=1$.
The toggle in row $m-1$ converts the first two bits to $01$.
The current $C_j$ excludes $A_j$. The lagged ordinary bit in
row $m-2$ also excludes the lag of $T_{j-2}$ in the settled row
$m-3$. The detailed boundary and parity checks are in
[GateEdge](GateEdge.lean), [GateFork](GateFork.lean),
[GateEntry](GateEntry.lean), [GateOrigin](GateOrigin.lean)
and [GateSpan](GateSpan.lean).

For $3\mid k$, $B(r)$ equals $D_m((p+1)m+2s-1)$ at $s=q+r$.
A one in this last sequence requires $A_s=1$. At $s>1$ it
also requires either a preceding one in the sequence or $C_{s-1}=1$.
At $s=1$ it would require $C_{(m-1)/2}=1$. Tracing that event back
to its start would give a zero of $A$ between 2 and $q+1$, excluding
an unbroken chain from 1 to $s\ge q+1$. In the remaining case we
trace the preceding $C$ run back to its start $x$. All its sites
have $A=0$. They are followed by ones of $A$ up to $s$.
This proves the last-drop test by [GateSpike](GateSpike.lean)
and [GateTest](GateTest.lean). The single-interval conclusion from
[the previous result](opening-bound.md) completes the proof.

### Why four sites suffice to charge a new run

For $k=3q+1$ let $P_s=E_{i-1}(ip+2s)$, and now $m=i-3$.
Here $G_s=E_{i-2}(ip+2s)$ for $1\le s\le\ell$.
For $3\le s<\ell$ a fresh $P_s$ requires $C_s=1$.
Also $C_s=1$ implies $G_s=G_{s-1}$. The first assertion follows
by excluding the lag in row $i-1$ and testing the western ordinary
entry in row $i-2$. The second follows from two consecutive
ordinary steps in that row, once both lags vanish. These claims
are [FourPhase](FourPhase.lean) and [FourCopy](FourCopy.lean).

Starting with any $B(a)=1$ at $a\ge2$, consider a later start
of $B$ at $r$. It requires $P_{r-1}=1$, whereas $G_a=1$ excludes
$P_a$. Follow that $P$ run left to its first site $s$. There
$C_s=1$ and $G_s=0$. Follow the $C$ run left to its first site
$j$. Copying $G$ at each step prevents crossing $a+1$. Thus
$a+2\le j<r$ and $G_{j-1}=G_j=0$. This is precisely a site counted
by $M$, by [FourWitness](FourWitness.lean).

For successive selected sites $j,t$ with intervening $B(r)=1$
we have $j<r\le t-2$. There must be a one of $A$ **strictly between**
$j$ and $t-2$. Otherwise the forced $H_m(S+2t-3)$ propagates left
through these zeros of $A$, giving $H_m(S+2u+1)=1$ for $j\le u\le t-2$.
At each step this excludes the lag of $C_{u+1}$. Since $C_j=1$,
the ordinary entries propagate right through $t-2$. Copying would
give $G_r=G_j=0$, a contradiction. See [GateReturn](GateReturn.lean),
[GateChain](GateChain.lean) and [FourSpacing](FourSpacing.lean).

Consequently $t-j\ge4$ and there are at least four changes of $A$
between $j$ and $t$. For any interval $[a,a+n]$ with $a\ge2$
and $a+n<k$, the number $N$ of one-runs of $B$ on that interval
satisfies

$$
 4N\le n+5,\qquad N\le1+M_{a,n},\qquad 4N\le V(A;[a,a+n])+6.
$$

In this interval version count the matching patterns on $(a,a+n]$,
padding $G$ with zeros past $\ell$. The first selected site is
at least $a+2$ and costs at least two changes. The last lies strictly
before the last charged start. These estimates include a run that
began before the interval. Taking $a=3$ and $a+n=\ell$, the first
two sites cost at most one more run. See [RunTariff](RunTariff.lean),
[RunPrices](RunPrices.lean) and [FourPrices](FourPrices.lean).

## Verification and credit

The game theorems are `extra_trigger`, `agree_without_trigger`,
`no_charge`, `one_test_cost` in [GateGame](GateGame.lean) and
`four_interior`, `four_runs`, `four_cost`, `four_cap`,
`fourth_total` in [FourGame](FourGame.lean).
See the [68 axiom reports](gate-axioms.txt) and
[Lean replay instructions](README.md#verification-and-replay).
The new theorem dependencies use only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` or subsets of them.

Separate finite checks, using the [direct legal moves](fast_check.cpp)
and the [test script](gate_check.py), are reproducible here.

```sh
c++ -std=c++17 -O3 fast_check.cpp -o fast_check
./fast_check 960 > fast960
python3 gate_check.py < fast960
python3 gate_check.py --synthetic
```

* Of 316 multiples of three from 15 through 960, 50 passed the
  last `010` condition and 38 also passed the additional bit test.
  The direct table omits site zero, so the script conservatively
  retains a test at $x=2$. There were no such tests in this range.
* On 315 rows $k=3q+1$ from 16 through 958, the maximum $R$ was 7
  and $R\le2$ on 203 rows. No extra fill occurred in the direct table.
* The separate synthetic check exhausts 600,478 choices of control word,
  nonempty start list and compatible mark list for intervals of lengths
  1 through 13. Of these, 47,514 have at least three starts. Fourteen
  choices with at least two starts attain $4N=n+5$. This checks the
  counting step only. It makes no claim that these configurations occur
  in the game.

Work by gitfalconhub with Codex and independent agent analysis.
Earlier exploratory discussion used the Antigravity desktop app.
The [paired-row background](paired-rows.md) credits Ho2ru and
UlteriorAI. [Game definitions](../lean/BacherDefs.lean) are credited
to Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the original problem. No priority claim is made.
