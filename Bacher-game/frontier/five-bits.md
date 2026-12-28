# Tracking a five-bit alternation in Bacher's game

A change in the last two bits of a new `10101` has one of six explicit
witnesses in earlier rows. For each of the six there is a position where it is the only witness in this list.
This is a statement about ordinary moves, at any two consecutive even
samples. It is also useful to know how many alternations would have
to occur if the [pair construction](third.md) fails.

## Exact update

Use the [run-bound notation](run-bound.md). Put $m=i-1$, $h=i-2$,
$x=(2n+1)i+2r$, $y=x+i$ with $1\le r<k$, $n\ge1$, $k\ge5$.
Write $f=W_n$, $g=W_{n+1}$ and $L=E_i(y-2)$, the already updated bit
on the left. The five control bits are

$$
 u=E_m(y),\quad v=E_m(y-1),\quad p=E_m(x),\quad
 w=E_i(x-1),\quad b=H_i(x-1).
$$

The ordinary recurrences at $y$, $y-1$ and $x$ give

$$
 g(r)=\neg u\land (v\lor L\lor w)\land(p\lor w\lor f(r)\lor b).
$$

The two mixed entries at $y-1,y-2$ vanish by even quotient.
Also $v$ and $p$ cannot both be true by the lag move in row $m$.
Thus the update, with controls fixed, uses one of five functions
of $L,f(r)$, namely a constant, a copy of either input or their
conjunction. With both inputs zero a one requires
$\neg u\land(w\lor(v\land b))$. With both inputs one a zero requires
$u$. See [FlowTruth](FlowTruth.lean). [FlowCopy](FlowCopy.lean)
also gives a two-way copy rule under extra conditions on earlier rows.

### An exact change identity

On the edge ending at $r$, count one creation if
$f(r-1)=f(r)=g(r-1)\ne g(r)$. Count one erasure if
$f(r-1)\ne f(r)=g(r-1)=g(r)$. Write $C,B$ for their respective
totals on $[a,b']$ and $d(r)=[f(r)\ne g(r)]$. Then

$$
 V(g)+d(b')+2B=V(f)+d(a)+2C.
$$

Indeed the edge contribution on the left minus the two change
terms on the right is zero after adding the creation and erasure
corrections. This follows by the sixteen choices of the four bits.
Summing cancels every interior $d$. A creation requires a forced value
which did not already force that same value on the preceding site.
One run of identical forced values thus contributes at most once.
See [CopyCost](CopyCost.lean), [ForceBalance](ForceBalance.lean),
[FlowBand](FlowBand.lean) and `flowBound` in [RunGame](RunGame.lean).

## The six witnesses

Suppose $5\le r<k$ and $g(r-4),\ldots,g(r)$ is `10101`.
If $(f(r-1),f(r))\ne(0,1)$, at least one of the following is one.

| Witness | Earlier-row value | First sole example $(k,n,r)$ in the check |
|---|---|---|
| 1 | $E_m(y-2)$ | $(130,9,122)$ |
| 2 | $E_m(y-6)$ | $(221,5,189)$ |
| 3 | $D_h(x-1)$ | $(89,11,53)$ |
| 4 | $D_h(x-3)$ | $(262,16,255)$ |
| 5 | $E_h(x-3)$ | $(116,14,64)$ |
| 6 | $E_m(x-i-2)$ | $(63,3,20)$ |

The example column means that the indicated bit alone was true
among the six. The [checker](run_check.cpp) prints $t=2n$.

To prove the statement first assume witness 1 is absent. In the last
triple the left one forbids $E_i(y-3)$. The hole therefore requires
$E_i(x-2)=1$. In turn $f(r-1)=0$ and $w=0$. The right one and the
hole force $v=1$ by the exact update. Hence $p=0$ and a missing
$f(r)$ requires $b=1$. In exactly the same way, the first triple
and the absence of witness 2 imply $E_m(x-4)=0$.

Now suppose $b=1$. Both $D_m$ and $H_m$ vanish at $x-1$.
Without witness 3 the odd-odd rule forces $D_m(x-2)=1$, so
$D_m(x-3)=0$. Without witness 4 we must have $H_m(x-3)=1$.
Indeed if it were zero then $D_m(x-4)=1$. This rules out $H_i(x-4)$.
With $E_i(x-3)=0$ the odd quotient gives $H_i(x-3)=1$, contradicting
$E_i(x-2)=1$.

Finally $H_m(x-3)=1$ implies $E_m(x-3)=H_m(x-4)=0$. With
$E_m(x-4)=0$ the remaining blockers for $E_m(x-3)$ are exactly
witnesses 5 and 6. This proves the claim. If the gate at $x-3$
in row $m$ has even quotient, already the last three bits `101`
and the absence of witnesses 1, 3 and 4 force the old pair $01$.
The extra assumptions in `signed_cross` sharpen witness 6 to a drop.

The proof is in [Notch](Notch.lean), [NotchTurn](NotchTurn.lean)
and [NotchIndex](NotchIndex.lean). [FlowApplication](FlowApplication.lean)
gives the actual game statements, including `fiveCount`, which bounds
the number of final occurrences by the number of sites supporting either
the preceding pair or a witness.

## A second way to force an answer

For $s=k-r<T$, put $x=(2s+1)i+2r$ and $Z_h=D_h\lor H_h$.
At both $z=x-2,x-i$ suppose $Z_h(z-2)=1$ and $Z_h(z-1)=0$.
For each $2s+1\le q\le 2T$ put $j=iq+2r$. Require
$E_h(j-1)=0$, $Z_h(j-2)=1$, and also $D_h(j-2)=1$ for odd $q$.
Then $F_k(r)=W_s(r)$ exactly. The two initial conditions force a
guard in row $m$ since $x=(2s+2)m+2$. The later conditions keep the
guard true at every step, and the bit toggles at each step.
See [DiagonalHold](DiagonalHold.lean) and `diagonalValue`
in [FlowApplication](FlowApplication.lean).

## Why count alternating blocks?

Take any fixed length $L\ge2$. In $[a,a+2N)$ let $A_L(c)$ count
starts $r$ of parity $c$ with the whole length-$L$ block inside,
where every bit is one on even sites and zero on odd sites.
Starts may overlap. The denominator $N$ counts all sites of the
chosen parity, including those too close to the end to start a block.
If there is no infinite pair family, the [prime-power argument](third.md)
gives a reduced residue class of odd indices. For each exponent $D$ it supplies
a step $m>0$ such that for every $L\ge2$ and $K\ge1$, sufficiently large
primes $p$ in that class and all $t\ge1$, at $k=p^{mt+1}$ we have

$$
 (K+1)2^L A_L(c)\ge KN
$$

on every interval with $(2N)^D\ge k$ inside the word, for both parities.
The [parity pattern count](ParityPatterns.lean) applied to the pattern
of $L$ consecutive marks proves the estimate since each marked bit
must be the prescribed one. [Oscillation](Oscillation.lean) proves the
lower bound and the converse sufficient test. For $K=4$ this requires
at least $N/10$ starts of `101` on even sites and at least $N/40$
starts of `10101` on even sites, with the corresponding reversed
bit values on odd starts. The two lengths may use different prime
thresholds. There is no proof that these frequencies are impossible
in all required rows.

## Finite evidence

For $5\le k\le960$ the ordinary-move checker visited 98,457,111
site updates, including 1,511,055 ending in `101` and 96,162
ending in `10101`. In 16,854 of the latter the old last pair
differed. The six witnesses occurred alone 273, 41, 504, 24, 685 and
296 times respectively.

For $8\le k\le960$ use $a=1$, $N=\lfloor(k-1)/2\rfloor$ and the final
word. The odd-start `01010` count was strictly below $N/40$ in
every row. For $35\le k\le960$ all four counts for $L=3,5$ and both
parities were strictly below the respective bounds above.
These tests concern a finite range of rows. The conditional theorem
requires a statement about arbitrarily large primes.

[Reproduction steps and credits](run-bound.md) ·
[Axiom reports](runs-axioms.txt). The ordinary-move enumerations
are independent of the Lean proofs. No priority claim is made.
