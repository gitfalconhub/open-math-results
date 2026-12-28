# Where the answer can change from one to zero

For every $k\ge5$, each final **10** in the ordinary answer word
of [Roland Bacher's game](https://mathoverflow.net/questions/401753)
already occurs **in the same two positions** in an earlier reading.
The reading uses one observation time per site. Each time is determined
by the preceding row and can be postponed independently.

There is also an [exact interval formula and a stronger test](interval-bound.md)
that needs only information from the preceding row.

## The comparison

Write $P(a,b)$ for the indicator that heaps $1,2,a,b$ lose. As in
[the earlier run comparison](run-bound.md), set
$i=2k$, $T=\lceil k/3\rceil+1$ and

$$
 E_i(j)=P(2i,2j),\quad H_i(j)=P(2i,2j+1),\quad D_i(j)=P(2i+1,2j+1).
$$

Take $W_n(r)=E_i(2in+2r)$ and $F(r)=W_T(r)$ for $1\le r<k$.
The [period theorem](earlier-rows.md) explains the choice of $T$.
For any window $[a,b]$ inside these sites let $V$ count changes along
its $b-a$ edges, and $J$ count occurrences of 10.

The times $s_r$ below have this property. For **any** choice
$s_r\le t_r\le T$, put $A(r)=W_{t_r}(r)$. Then

* $F(r)=1$ implies $A(r)=1$.
* $F(r)=1$ also implies $F(r+1)=A(r+1)$ whenever $r+1<k$.

In particular the set of final drops is contained in the set of
drops of $A$. On every such window we have

$$
 V(F)+F(a)=2J(F)+F(b)\ \le\ 2J(A)+A(b)=V(A)+A(a).
$$

There is no condition on the slope of $t_r$. The times may equal $T$.
See [DropGame](DropGame.lean), specifically `next_exact_bit`,
`fixedDrop` and `dropBound`.

## How the times are calculated

Use the [preceding row rule](narrow-strips.md) with $m=i-1$ and
$N_j=E_m(j)$. Let $G_j$ mean that $\lfloor j/i\rfloor$ is odd and
both $D_m(j)$ and $H_m(j)$ vanish. Define

$$
 R_j=N_j\lor(G_{j-1}\land\neg G_{j-2}),\qquad
 p(j)=j-1-[G_{j-1}],\qquad
 C_j=\neg R_j\land R_{p(j)} .
$$

For $1\le n<T$ consider
$x=(2n+1)i+2r$ and $y=x+i$. Let $h_r$ be 1 plus the last $n$
where $N_y=1$ or $C_x=0$, taking $h_r=1$ if there is none. Put

$$
 s_1=h_1,\qquad s_r=\max(h_r,h_{r-1}-1)\quad(r\ge2).
$$

For $h_r\le n<T$ the exact update becomes

$$
 W_{n+1}(r)=W_n(r)\land(N_{y-1}\lor W_{n+1}(r-1)).
$$

To see this, the rule $E_i(j)=\neg(R_j\lor E_i(p(j))\lor E_i(j-i))$
gives $E_i(x)=\neg W_n(r)$ when $C_x=1$. Also $E_i(x-1)=0$.
For $p(x)=x-1$ the reset forces this directly. Otherwise both
$G_{x-1}$ and $G_{x-2}$ hold and the reset at $x-2$ forces
$H_i(x-2)=1$ by [the two consecutive gates lemma](WestGate.lean).
That rules out $E_i(x-1)$. At $y$ and $y-1$ the corresponding
west gates are closed. Substitution gives the displayed update.
See [OneRequest](OneRequest.lean), `empty_west` and `erosion`.

Thus each site can only lose its one after $h_r$. If $F(r)=1$, the
left input to site $r+1$ is always one in every step after $t_{r+1}$,
because $t_{r+1}+1\ge h_r$. This proves both statements. The
[formal proof of the drop bound](FixedFalls.lean) also works directly
from the necessary conditions for a gain or a loss.

### Why the neighboring time matters

Simply reading $W_{h_r}(r)$ can miss a drop. At $k=35$ the drop
after site 12 disappears in this unadjusted reading.

| Reading | Sites 1 through 34 |
|---|---|
| Final and adjusted | `1111110111110000001111111111111000` |
| Unadjusted | `1111110111111000001111111111111000` |

At $k=51$ the unadjusted $V+A(1)$ is 3 while the final $V$ alone is 4.

## A separate bound using potentially earlier times

The [local clock](LocalClock.lean) tests a weaker condition than the
one defining $h_r$. Record the last $n$ with either of these events

* $\neg N_y\land\neg C_x$.
* $N_y\land\neg N_{y-2}\land\neg N_{x-i}\land\neg N_{x-i+2}$.

Read at any time $u_r$ after that last event, starting at 1 when
there was none, and no later than $T$. Join two adjacent observed
ones at $r,r+1$ precisely when both conditions hold

* $W_{t+1}(r)=1$ for $u_{r+1}\le t$ with $t+1<u_r$.
* $W_t(r+1)=1$ for $u_r\le t<u_{r+1}$.

Only values up to each site's own reading are used. Each connected
component can support at most one final run of ones. Indeed a final
one needs the same site to be one all the way back to its own reading,
by exclusion of the first event. Between two surviving sites of a
component, advance time from left to right. A missing interior one
with its new left neighbor on and its old site and old right neighbor
on would require the second event. The two joining conditions supply
these values whenever a neighboring site has yet to reach its reading.

For $C$ components inside the window this gives
$V(F)+F(a)+F(b)\le2C$. See [FreeReads](FreeReads.lean) and
[ClockGame](ClockGame.lean), `any_clock_bound`.

## Checks and scope

The [finite check](interval-bound.md#reproduction) through $k=960$
has 20,801 final drops, all present at their original positions among
23,777 adjusted drops. The unadjusted reading misses 483.
The theorem gives a comparison for every $k\ge5$. Proving a
uniformly small rate for the comparison word is a separate task.
See [the interval test](interval-bound.md) for attribution and scope.
