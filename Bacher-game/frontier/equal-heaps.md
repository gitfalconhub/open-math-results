# Bacher's game on two equal variable heaps

Write $A(x)$ for the losing indicator of the multiset $\{1,2,x,x\}$, with
the two copies counted separately. A change means $A(x)\ne A(x+1)$.
Let $V(x,n)$ count changes on the $n$ edges from $x$ through $x+n$.

**Theorem.** For even $x\ge4$, the position loses exactly when
$x\equiv6\pmod8$. For every positive multiple $x$ of eight, the eight
values starting at $x$ are

$$
 0,\ 1,\ 0,\ 0,\ 0,\ 0,\ 1,\ 1-d,
 \qquad d=P(x+1,x+5),
$$

where $P(a,b)$ is the losing indicator for $\{1,2,a,b\}$.
Consequently $V(8t,8n)=4n$ for $t\ge1$. For **every** $x\ge8$
and $n\ge0$,

$$
 |2V(x,n)-n|\le3.
$$

The constant three is attained with either sign. For instance from $8t+2$
to $8t+5$ there are no changes. From $8t+5$ to $8t+10$ there are four.

This is the equal-heap boundary of the two-dimensional game table.
The variation problem away from the boundary in [the last update](common-bound.md)
and Bacher's original infinite-set problem remain open here. Duplicate
heaps are legal game positions but cannot give two distinct elements of
a set.

## The triangular rules

Use the [paired rows](paired-rows.md)
$E_b(c)=P(2b,2c)$, $H_b(c)=P(2b,2c+1)$ and
$D_b(c)=P(2b+1,2c+1)$. For $2\le b<c$, each of the following
entries is one precisely when all the listed blockers vanish.
The additional quotient condition is in the last column.

| Entry at $(b,c)$ | Blockers | Gate |
| --- | --- | --- |
| $E$ | $E_{b-1}(c), E_b(c-1), E_{c-b}(b), H_b(c-1)$ | always |
| $H$ | $D_{b-1}(c), H_{b-1}(c), H_b(c-1), E_b(c)$ | $\lfloor c/b\rfloor$ odd |
| $D$ | $D_{b-1}(c), D_b(c-1), H_b(c), H_{c-b}(b)$ | always |

The last blocker of $D$ comes from subtracting the smaller odd heap
from the larger. It can be active even at $c=2b$. The rule for $H$
continues to hold for $c=b$, with $H_b(b-1)=0$.
For equal heaps, playing on the two copies leaves just one of them.
The three-pile option then gives

$$
 E_b(b)=[b\text{ odd}]\land\neg E_{b-1}(b),\qquad
 D_b(b)=\neg D_{b-1}(b)\land\neg H_b(b).
$$

These formulas follow directly from the multiset rule in
[HeapCorner](HeapCorner.lean) and [HeapTriangle](HeapTriangle.lean).
[HeapSeeds](HeapSeeds.lean) uses the prior verified small table and
odd-row theorem. Row 1 has $E_1=D_1=[c\text{ odd}]$, $H_1=0$ for $c\ge2$.
For $c\ge4$, $E_2(c)=[4\mid c]$, $H_2(c)=[c\equiv2\pmod4]$.
Also $H_3(4)=1$, and from column 6 the third row has the same
parity rule as the first. In particular $E_4(c)=0$ at odd $c\ge7$.

## Why the induction closes

Let $i\ge4$ be a multiple of four and assume $H_{i-1}(i)=1$.
The initial case is $H_3(4)$. Write $d=D_i(i+2)$.

1. The seed kills $D_{i-1}(i)$ and $E_{i-1}(i+1)$. Thus
   $D_i(i)=E_i(i+1)=H_{i+1}(i+1)=1$. At column $i+2$,
   $E_i(i+2)=H_i(i+1)=D_i(i+1)=H_2(i)=0$. The two rules for
   $H_i,D_i$ there give $d=H_{i-1}(i+2)$. See [HeapFront](HeapFront.lean).
2. The key is $E_i(i+3)=d$. For $i=4$ both sides vanish by the small
   rows. Otherwise $E_{i-1}(i+2)=0$ by its lag $E_3(i-1)=1$.
   When $d=1$, the mixed entry above kills $E_{i-1}(i+3)$ and
   $H_i(i+2)$, so $E_i(i+3)=1$. Conversely, suppose $E_i(i+3)=1$
   but $d=0$. Then $D_{i-1}(i+2)=1$ because the other blockers of
   $D_i(i+2)$ are absent. Now $E_{i-1}(i+3)=0$ with its lag
   $E_4(i-1)$ and both western entries zero. Hence $E_{i-2}(i+3)=1$.
   This kills $H_{i-2}(i+2)$. The entry $D_{i-2}(i+2)$ is already
   killed, and $H_{i-1}(i+1)=0$ by the seed. All four blockers of
   $H_{i-1}(i+2)$ vanish, a contradiction. See [HeapHinge](HeapHinge.lean).
3. The next entries are shown below, in $E,H,D$ order. Put $\bar d=1-d$.
   The two choices lead to the same new seed. See
   [HeapShuttle](HeapShuttle.lean) and [HeapRelay](HeapRelay.lean).

| Row | $i+1$ | $i+2$ | $i+3$ | $i+4$ |
| --- | --- | --- | --- | --- |
| $i+1$ | $010$ | $00\bar d$ | $\bar d\,d\,0$ | $0**$ |
| $i+2$ | | $0d0$ | $0\bar d\,d$ | $d00$ |
| $i+3$ | | | $10\bar d$ | $010$ |

A star is unused. For example, $E_{i+2}(i+3)$ vanishes because
either the northern ordinary entry or the western mixed entry
is one. Thus $E_{i+3}(i+3)=1$. In the last column the cross
$H_2(i+2)=1$ kills $D_{i+2}(i+4)$, and either the ordinary entry
or the prior mixed entry kills $H_{i+2}(i+4)$. The lag $E_1(i+3)=1$
kills $E_{i+3}(i+4)$. This proves $H_{i+3}(i+4)=1$ as needed.

[HeapDiagonal](HeapDiagonal.lean) carries out the induction and
[HeapOctet](HeapOctet.lean) translates it to the original positions
with $x=2i$. The eight successive change indicators are
$1,1,0,0,0,1,d,1-d$. Their sum is four. Twice the sum minus
length lies in $[-1,2]$ on every prefix starting at 8. Subtract two
such prefix expressions to obtain the interval bound in
[HeapVariation](HeapVariation.lean).

## Checks and attribution

The [axiom report](corner-axioms.txt) covers all 31 named checks in
these ten modules. It uses only `propext`, `Classical.choice` and
`Quot.sound` or subsets. See the [Lean replay instructions](README.md#verification-and-replay).
The separate [finite check](corner_check.cpp) enumerates legal moves
on the original piles using the table method of [fast_check.cpp](fast_check.cpp).

```sh
c++ -std=c++17 -O3 corner_check.cpp -o corner_check
./corner_check 3200
```

This checks 3,199 even diagonals and 800 blocks. The free bit is zero
358 times and one 442 times. Over the 6,392 edges from 8 to 6,400,
the minimum and maximum signed discrepancy among all intervals
are $-3$ and $3$.

Work by gitfalconhub with Codex and independent agent analysis.
The [paired-row background](paired-rows.md) credits Ho2ru and UlteriorAI.
The [game definitions](../lean/BacherDefs.lean) are credited to Sudharsan
Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the problem. No priority claim is made.
