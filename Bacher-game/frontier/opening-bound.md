# At most two additional changes on rows divisible by three

For $k\ge12$ write $q=\lfloor k/3\rfloor$. In the notation of
[the earlier reading](suffix-transfer.md), write $F=F_k$ for the
final binary word and $W=W_q$ for the earlier reading on the same
sites $1,\ldots,k-1$. Let $V$ count changes between adjacent bits
without wraparound.

**If $3\mid k$, then on every interval of sites**

$$
V(F)\le V(W)+2.
$$

In fact the last step can only set one interval to ones. We identify
that interval using the preceding row below. There is a second bound
which applies **to all three residue classes**.

Put $b=2q+2$, $a=2+(k\bmod 3)$ and $\ell=k-b$. Form the word
$G_r=F_{k-1}(r+2q)$ for $1\le r\le\ell$, padding by zeros on the
right. Let $N$ count occurrences of `001` in $G$ ending at sites
$a+1$ through $\ell$. Then on the full word

$$
V(F)\le V(W)+2N+a,\qquad
3N\le q-2.
$$

The second inequality follows from nonoverlap and $\ell-a=q-4$.
The earlier and final words agree at all $r>\ell$, gaining one
more site compared with [the two-input test](suffix-transfer.md).
A count depending only on the number of sites can lose a lot here.
It pays for possible triples even on words containing none.

These bounds control **the increase** in variation. A sufficiently
strong bound on $V(W)$, or on windows in $W$, is still needed to
apply the [pair-family criterion](third.md). The original question
about every finite subset remains open.

## Two diagonal steps give the second zero

Recall the [three local equations and the phase bounds](earlier-phase.md).
Write
$i=2k$, $\eta=3b-i\in\{2,4,6\}$, and
$m,h,c,g,d,e=i-1,i-2,\ldots,i-6$, respectively. For site $s$ set

$$
x=(b-2)i+2s,\quad y=x-i,\quad u=x+i,\qquad
P_s=E_m(x),\quad B_s=H_i(u-1)=D_m(u-2),\quad J_s=E_i(u-1).
$$

Here $P_s$ denotes an auxiliary ordinary bit. The
[previous update](suffix-transfer.md) gives
$F_s=W_s\lor B_s\lor J_s$. Each $B_s$ needs $G_s$ and continues
when $G_{s+1}=1$. A one in $J_s$ needs $s\ge2$, $B_{s-1}=1$,
$B_s=0$ and $P_s=1$ by [FastTile.spill](FastTile.lean).
Also $G_s=1$ implies $E_h(x)=1$, since $H_h(u-2)=1$ and the
toggle at $u-2$ reads $E_h(x)$.

We claim that for $a\le s\le\ell+1$,

$$
E_m(y)=0,\qquad P_s=1\ \Longrightarrow\ G_{s-1}=G_s=0. \tag{1}
$$

Here $2s+\eta\ge9$, $2s+\eta\le b+2$. The following table lists
the pairs of columns used, with the differences of the first one
from $(b-2)$ times its row and of the second one from $(b-1)$
times its row. Write $\alpha=2s+\eta$.

| Row | Columns | Lower difference | Upper difference |
|---|---|---:|---:|
| $d=i-5$ | $y-5,y-3$ | $2b+\alpha-15$ | $-b+\alpha+\eta-8$ |
| $g=i-4$ | $y-4,y-2$ | $b+\alpha-12$ | $-2b+\alpha+\eta-6$ |
| $c=i-3$ | $y-3,y-1$ | $\alpha-9$ | $-3b+\alpha+\eta-4$ |

Row $e$ is in phase by $(b-2)d$. Hence on the closed quotient
$b-2$ of $d$, $D_d$ is the odd-column indicator, starting at zero.
At the possible upper equality in the first line, $\eta=6$ and $d$
itself is already in phase. Thus both odd $D_d$ bits in the table
are ones. Through a closed gate a diagonal step down and right
preserves a $D$ one, since it excludes both blockers. We get both
$D_g$ ones and both $D_c$ ones. Now $D_h$ or $H_h$ holds at $y-2$,
while neither holds at $y-1$. Consequently $H_m(y-2)=0$. The
gate of $m$ is open at $y-1$, so $E_m(y-1)$ or $H_m(y-1)$
holds, giving $E_m(y)=0$.

The $G_s$ exclusion follows by vertical exclusion. If $G_{s-1}=1$,
then $E_h(x-2)=1$. This kills $E_h(x-1),E_m(x-2)$. The gate of $m$
at $x-2$ is closed, and the remaining lag at $x-1$ is the zero
$E_m(y)$. Therefore $E_m(x-1)=1$, excluding $P_s$. This proves (1).
See [EarlyDiagonal](EarlyDiagonal.lean), [EarlyCharge](EarlyCharge.lean)
and [EarlierBit](EarlierBit.lean).

## Paying for a new rise

For $s\ge2$, a fresh $B_s$ forces $P_{s-1}=1$. Indeed the one
$D_m(u-2)$ kills $D_m(u-3)$. Its northern blocker $D_h(u-3)$
is zero, and $D_m(u-4)=B_{s-1}=0$. Thus $H_m(u-3)=1$,
killing $E_m(u-3)=\neg P_{s-1}$.

Equation (1) excludes $J_s$ for $s\ge a$, since $G_{s-1}$ would be
one. Beyond $\ell+1$ this exclusion is automatic. At $s\ge a+1$,
a new rise of $F$ absent from $W$ therefore requires a fresh $B_s$.
Apply (1) at $s-1$ to get `001` ending at $s$ in $G$.
See [DoubleZero](DoubleZero.lean).

In any interval $[l,r]$ with $l\ge a$, let $N'$ count these possible
endings in $(l,r]$. Counting rises and matching the endpoints gives

$$
 V(F;[l,r])+W_l+F_r\le V(W;[l,r])+F_l+W_r+2N'.
$$

To include the beginning of the string use $F_r\ge W_r$, allow
one for the left endpoint and at most $a-1$ earlier changes.
[OpeningCost](OpeningCost.lean) proves the counting lemmas and
[OpeningGame](OpeningGame.lean) gives `wider_agreement`, `new_rise`,
`triple_window`, `triple_cap` and `triple_total` for the game.

## Why multiples of three give just one interval

Here $\eta=6$, $a=2$, and row $h$ is in phase from
$(b-2)c+1=(b-3)i+1$. Consequently $E_h(x-1)=0$.
For $2\le s\le\ell+1$, (1) and the closed gate of $m$ at $x-2$
now give

$$
P_s=1\ \Longrightarrow\ P_{s-1}=1.
$$

Otherwise the ordinary bit at $x-1$ has no blocker. Thus the
$P$ ones in this range together with site 1 form an initial interval.
A fresh $B_s$ at any $s\ge2$ requires $P_{s-1}=1$, so **every**
previous $G$ is zero. Once present, $B$ continues through the run of
ones in $G$. Hence $B$ is empty or the first complete run of ones
in $G$. No $J$ can occur, including at site 1 by the gate condition.
It follows that $F=W\lor B$ and all sites following the first drop
of $G$ already agree. For $1\le l\le r<k$,

$$
 V(F;[l,r])+B_l+B_r\le V(W;[l,r])+2.
$$

Indeed the union has no changing edge unless one input changes, and
one interval has at most two boundary edges. The auxiliary bit is
also a direct game query. It is the losing bit at
$(1,2,4k,4(2kq+k+s)-1)$.
[FirstPulse](FirstPulse.lean) proves the initial-interval property,
[PulseBound](PulseBound.lean) counts changes, and
[SingleFill](SingleFill.lean) proves `single_fill`, `only_first`,
`after_first`, `pulse_cost` and `pulse_total` for the game.
All application theorems here are under `BCert.Row12.Powers`.

## Reproduction and credit

See the [42 axiom checks](opening-axioms.txt) and
[Lean replay instructions](README.md#verification-and-replay).
The separate numerical checks use the [direct table](fast_check.cpp)
and [opening_check.py](opening_check.py).

```sh
c++ -std=c++17 -O3 fast_check.cpp -o fast_check
./fast_check 960 > fast960
python3 opening_check.py < fast960
python3 opening_check.py --synthetic
```

Through row 960 the bound $V(W)+2$ on multiples of three and
$V(W)+2N+a$ elsewhere was below 30 percent of the number of edges
on each row from 63, and below 20 percent on each row from 279.
The direct table had no additional filled sites. The 239,168
abstract small tests therefore also exercise nonempty fills. Of
these tests 121,676 changed the output and 6,988 attained two extra
changes with a single interval. These tests are finite. They do not
show that the upper bound is attained by game positions.

Work by gitfalconhub with Codex, independent agent analysis, and
earlier exploratory discussion of public mathematics in the
Antigravity desktop app. The [underlying row work](paired-rows.md)
credits Ho2ru and UlteriorAI. The
[game definitions](../lean/BacherDefs.lean) are credited to
Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the original problem. No priority claim is made.
