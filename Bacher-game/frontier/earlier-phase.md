# An earlier guaranteed period for Bacher’s four-pile rows

For a third pile of 76 or 77, the answer to $(1,2,a,x)$ repeats
after adding 152 to $x$ whenever $x\ge1038$. The previous sufficient
threshold was 1186. We make no claim that 1038 is minimal.

This is an example of a general bound. If $m\ge7$ is odd, put

$$
b_m=2\left\lceil\frac{m+3}{6}\right\rceil,\qquad
R_m=mb_m,\qquad R_{m+1}=mb_m+1.
$$

For $i\ge7$ the two rows with third pile $2i$ and $2i+1$ both have
period $4i$ from last pile $2R_i$. Also $3R_i\le i^2+7i$.
[FastGame](FastGame.lean) proves `period`, `size` and `at76` in
`BCert.Row12.Faster`. There is an additional interval of guaranteed
zeros that gives [a bound on changes](suffix-transfer.md).

## Notation and the induction

Write $P(a,x)$ for a loss at $(1,2,a,x)$. Use the
[paired rows](paired-rows.md)

$$
E_i(j)=P(2i,2j),\quad H_i(j)=P(2i,2j+1),\quad D_i(j)=P(2i+1,2j+1).
$$

At $j>2i$ for $i\ge2$, a bit is 1 precisely when all its listed
blockers are 0. The middle line also requires $\lfloor j/i\rfloor$
odd, called an open gate.

| Bit | Blockers |
|---|---|
| $E_i(j)$ | $E_{i-1}(j), E_i(j-1), E_i(j-i), H_i(j-1)$ |
| $H_i(j)$ | $D_{i-1}(j), H_{i-1}(j), H_i(j-1), E_i(j)$ |
| $D_i(j)$ | $D_{i-1}(j), D_i(j-1), H_i(j)$ |

In phase, an odd row has $E_i=D_i$ equal to the indicator of odd
columns, and $H_i=0$. An even row in phase has all three zero at
odd columns. At even columns $E_i$ is the complement of its lag
$E_i(j-i)$, $H_i$ is 1 exactly at an open gate with $E_i=0$, and
$D_i$ is the complement of $H_i$. This implies the claimed period
by applying the lag twice and translating back to heap sizes.

The [earlier argument](earlier-rows.md) used $m+7$ in the numerator.
Here we retain the lag when examining a corner near the start
of the previous even quotient. [FastSeed](FastSeed.lean) supplies
$m=7,9,11,13,15$ from exact game entries and the row laws.
For odd $m\ge17$ put $b=b_m$. We have $m+3\le3b\le m+7$, $b\ge8$,
$2b\le m-1$ and $b_{m-6}=b-2$. Write

$$
h=m-1,\quad a=m-2,\quad g=m-3,\quad c=m-4,\quad d=m-5,
\qquad S=(b-1)m,\quad U=ba.
$$

Induction gives phase in rows $a,h,g,d$ from $U,U+1,bg,(b-2)(m-6)+1$
respectively. We first show $E_m(t+1)=0$ for every odd
$S\le t<bm$. For $t\ge U+3$, phase at $h$ forces $H_m(t-1)=0$.
Now $E_m(t)$ or $H_m(t)$ holds, as the gate is open and both
northern blockers of $H_m(t)$ vanish. Either excludes $E_m(t+1)$.

## Overlap and collision

Suppose instead $S\le t\le U+1$. The following consequences of the
blocker table are [FastOverlap](FastOverlap.lean).

* Even $x\in[S-3,U]$ have $D_g(x)=1$ because $S-3\ge bg$ and
  $U<(b+1)g$. This kills $D_a(x),H_a(x)$. For such $x\ge S-1$,
  the gate of $a$ at $x-1$ is open and $H_a(x-2)=0$, so also
  $E_a(x)=0$. Phase of $a$ supplies the later zeros.
* At odd $x\ge S-2$, $D_a(x)$ or $H_a(x)$ holds by the $D$ rule,
  hence $H_h(x)=0$. At odd $S\le x\le U+1$ this and the open
  gate at $x-1$ give $E_h(x)=0$.
* At odd $x\ge S$, $D_h(x)$ forces $H_a(x)$, hence $E_a(x)=0$.
  The only possible blocker left is $E_a(x-a)$.

Assume $E_m(t+1)=1$. Put $y=t-a$. The zero $E_h(t+1)$ now
forces $E_h(y)=1$. Thus $D_h(t)=0$ by the last implication and
vertical exclusion. As $E_m(t)=H_m(t)=0$, we must have $H_m(t-1)=1$.
This also gives $t\ge S+2$ since the gate at $S-1$ is closed.
Consequently $D_h(t-1)=H_h(t-1)=0$ and $D_a(t-1)=0$ force
$D_h(t-2)=1$, giving $E_a(y-2)=1$.

The two ones $E_a(y-2), E_h(y)$ force $E_h(y-2),E_a(y-1),E_h(y-1)$
to vanish. The gate of $h$ at $y-2$ is closed. The only remaining
blocker for $E_h(y-1)$ is therefore $E_h(z)=1$, with

$$
z=y-m,\qquad (b-3)m+4\le z\le(b-2)m-2b+3.
$$

Crucially, we still have $E_a(z+a)=1$. See
[FastExchange](FastExchange.lean).

## The corner

On the even quotient $b-2$ of $c$, $D_c$ alternates with ones at
odd columns. Indeed at $(b-2)c$ the row $d$ is in phase with
$D_d=1$. Then $H_c=0$ throughout the quotient and $D_d=0$ at every
odd column. This interval contains $z-4$ through $z-1$.
Put $V=(b-2)g$. We have $z\ge V+1$.
The $D$ recurrence gives $D_g(z-1)=1$, so both $D_a(z-1)$ and
$H_a(z-1)$ vanish. The gate at $z-1$ in row $h$ is open, so
$E_h(z)=1$ forces $H_h(z-2)=1$.

If $z\ge V+3$, also $D_g(z-3)=1$. Thus $D_a(z-3)=0$ and
$D_g(z-2)=0$ give $D_a(z-2)$ or $H_a(z-2)$, a contradiction.
For $z=V+1$ the argument at $z-3$ is unavailable. Instead set
$u=z+g-1=(b-1)g$.

1. **$E_g(u+1)=0$.** Row $d$ is in phase throughout $[u-2,u+1]$,
   and the gate of $c$ is open at $u-1$. Thus $E_c(u)=H_c(u)=0$.
   Suppose $E_g(u+1)=1$. At $u$ the gate of $g$ has just opened,
   so $H_g(u-1)=0$. The zeros $H_g(u), E_g(u)$ now require
   $D_c(u)=1$, and hence $H_d(u)=1$. The phase toggle gives
   $E_d(u-d)=1$. This kills $E_c(u+1-c)$. All blockers of
   $E_c(u+1)$ vanish, contradicting the supposed one below it.
2. **$E_a(z+a)=0$.** The one $D_c(z-2)$ kills $D_g(z-2)$ and
   $H_g(z-2)$. Since $H_h(z-2)=1$, the $D$ rule gives
   $D_a(z-3)=1$. The gate of $a$ at $z-2$ is open, so
   $E_a(z-2)=1$. It kills $E_a(z-1)$ and its translate
   $E_a(u)$. With the closed gate at $u$ and step 1, the $E$
   rule gives $E_a(u+1)=1$, killing $E_a(u+2)=E_a(z+a)$.
   This contradicts the retained lag.

See [FastCorner](FastCorner.lean) and [FastTurn](FastTurn.lean).
The local contradiction completes the even-column clearance.

## Reset

At $bm$, $D_h(bm)=1$ excludes $D_m(bm)$. At later odd columns
both the preceding even $E_m$ entry and the even lag vanish by
the clearance or induction. Row $h$ is in phase. This gives the
odd-column ones, excluding the following even entries. The
[reset proof](FastReset.lean) and [induction](FastBound.lean)
give the phase from $bm$ and pass it to the even partner one column
later. They also preserve the conclusion $E_m(j)=0$ for every
even $j>S$ when $m\ge17$.

[Verification and credit](suffix-transfer.md#verification-and-credit)
apply to both notes.
