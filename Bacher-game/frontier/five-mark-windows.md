# Five inverse tests and many distinct positions in a preceding row

This note supplements [the formal bounds and reciprocal tests](five-marks.md).
It addresses a necessary condition for
failure of the two-addition family in [Bacher’s game](https://mathoverflow.net/questions/401753).
The game-side implications are checked in Lean. Sections 2 to 4 below
are a written number-theory argument, with no Lean verification claimed.

## 1. The arithmetic input to the game

Let $K=2u+1$, with $u$ odd. Say that $z$ is marked modulo the odd
integer $Q$ if $0<z<Q$, it is coprime to $Q$, and its least positive
inverse is even. Let $n$ be odd and $n\ge 3$. Use $r=2n-2$ and require

$$
 (4n+16)^2\le 2(K+1),\qquad \lfloor u/n\rfloor\text{ odd},
 \qquad
 \begin{cases}
 n \text{ marked modulo }u,\\
 r,r+1,r+2,r+3 \text{ all marked modulo }K.
 \end{cases}                                                     \tag{1}
$$

Call (1) a packet. Let $\mathcal F$ mean the existence of an infinite
set of integers greater than 2 for which adjoining any **two** to 1 and
2 always gives a good four-set. All fifteen nonempty subsets are
required to be losing positions. If $\mathcal F$ fails, every reduced
class of odd integers modulo an odd modulus admits a reduced subclass
$S$ of odd integers modulo $M$ above a fixed lower bound, with the
following property. For $K\in S$, each $n\in S$ satisfying (1) forces

* a final 1010 at $r,\ldots,r+3$ in $F_K$, and
* one losing position with first heaps $1,2,4K-2$ or $1,2,4K-1$ and
  a specific last heap representing the start or last creation of a
  persistent 10 on this band.

**The last heaps are pairwise distinct for all such $n$ in the same
row.** The key site belongs to $[r-1,r+2]$. The words, key assignment
and small-row threshold are as in the game proof. The first-sample
case is included. This is not a lower bound on the number created
strictly after the first sample.

Here is the new link. There are no late hits at scales 1 and 2 in
the same subclass, by `commonMiss`. The four marks therefore give
1010. The fifth mark at odd $n$ says the two-heap position $(u,n)$
is losing. Exchange the heaps. Since $u$ is odd and coprime to $n$,
the scale-two exclusion at $n$ forces the late four-heap probe at
$(2n,2u)$ to vanish. By the size hypothesis this already gives
$E_{4n}(4u)=0$. The odd quotient then implies $H_{4n}(4u)=1$.
This is exactly the single crossed mixed bit in the first-sample
rule `mixed_band`. The proof works without any divisibility alignment
of $K+1$ with these sites. See `PinSwap.lean` and `PinPacket.lean`,
especially `packet_course`. They use the game and subset reductions
credited in the [paired-row](paired-rows.md) and [distinct-drop](drop-keys.md)
notes, including the work of Ho2ru and UlteriorAI.

## 2. Statement of the written estimate

Fix $0<\theta<1/2$. Write the members of $S$ as $n=b+2Mx$ for
integer $x$ above a cutoff. There exists a fixed $0<\delta<1/100$
and arbitrarily large $K\in S$ such that **every** interval $J$ of
$N\ge K^\theta$ consecutive $x$ within

$$
 \sqrt{u/(8-\delta)}\ \le n\le\ \sqrt{u/(8-2\delta)}                \tag{2}
$$

contains at least $N/2048$ packets. In particular a single $K$ has
$\gg_S\sqrt K$ distinct required positions when one fixes, say,
$\theta=1/3$. The implied constant and the construction are very
inefficient. This is a lower bound on required activity under a
negative hypothesis. It supplies no incompatible upper bound.

The argument adapts the smooth-value construction of
[Balog and Wooley, `2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf#page=5)
and the iterated modular differencing in
[Polymath, Remark 4.15](https://arxiv.org/pdf/1402.0811#page=36).
The reciprocal test introduces an extra modulus $u$,
which can have forced prime factors in common with $M$.

### Preparing the two moduli

Choose an odd representative $b$ of $S$. At each $q^a\parallel M$
choose a lift of $K\equiv b\bmod q^a$ with
$v_q(K-1)=\min(v_q(b-1),a)$, interpreting $v_q(0)=\infty$.
This only requires congruences modulo $q^{a+1}$. Also fix
$K\equiv3\bmod4$. Then with $g=\gcd(b-1,M)$,

$$
 u=gV,\qquad V\text{ odd},\quad (V,M)=1,\quad (K,V)=1.
$$

The $g$ part of the inner inverse test contributes just a constant
unit and phase on this progression of $n$, since $g\mid M$.
If $g=1$ take this factor to be 1. Omit modulus-one factors throughout.
The initial congruences can all be imposed modulo $4M^2$.

Choose coprime odd squarefree $e_0,e_1>1$ with
$\phi(e_i)/e_i<\theta/3$. One can take disjoint finite products
of primes, by divergence of the harmonic series and the Euler
product bound for its partial sums. Put $D=e_0e_1$ and
$s=3+\tau(e_0)+\tau(e_1)$, where $\tau$ counts divisors.

We claim that for each fixed small $\lambda>0$ and any prescribed
lower bound on primes, there are two sufficiently large **fixed**
primes $p_0,p_1$, one in each of $K,V$ to exact exponent two,
and arbitrarily large $K$ fitting the above congruences such that

1. each of $K,V$ has a factorization into at most $2+\tau(e_i)$
   pairwise coprime factors, one of which is $p_i^2$, each
   $\le K^{\theta/2}$,
2. every prime in $KV$ is above the prescribed bound and
   $\sum_{q\mid KV,\ q\text{ prime}}1/q<\lambda$.

To see this, increase the bound $P$ past $D,4M^2$ and take it large
in terms of $D/\lambda$. Choose distinct $p_i>P$, as large as the
subsequent fixed-frequency argument requires. First choose $A$ with
the prescribed congruences and $C_0=A,\ C_1=(A-1)/(2g)$. Require
$C_i\equiv p_i^2\bmod p_i^3$ by CRT. For all remaining primes up
to $Y>\max p_i$ outside $2M$ avoid the at most two forbidden classes
$A=0,1$. The normalized values are already units at primes in $2M$.
Choose one sufficiently large positive $A$ in this progression for
which the sum of reciprocals of primes in $C_0C_1$ is $<\lambda/2$.
Indeed the expected tail over $Z$ successive positive parameters is
at most
$2\sum_{q>Y}q^{-2}+O_Y(\log Z/Z)$ by counting residue classes.
The designated primes are arbitrarily large. Here and below the error
from counting roots uses $\sum_{q\le Z^B}1/q=O_B(\log Z)$, for fixed
$B$ and with even the sum over all integers as an upper bound.

Choose $B$ divisible by $4M^2$ such that $B/A=z_0^{e_0}$ and
$B/(A-1)=z_1^{e_1}$. For each prime in $4M^2 A(A-1)$ use CRT
on its exponent in $B$ to match the exponents in $A,A-1$ modulo
$e_0,e_1$ respectively and take the exponent sufficiently large.
There is no need for additional primes. Take

$$
 K=A+B t^D,\qquad X_i=z_i t^{D/e_i},\qquad
 (K,V)_i=C_i(1+X_i^{e_i})
      =p_i^2(C_i/p_i^2)\prod_{d\mid e_i}\Phi_{2d}(X_i).            \tag{3}
$$

Here $(K,V)_0=K$ and $(K,V)_1=V$. Take $t$ a multiple of a fixed
$T_0$ containing all primes through $P$ and all primes in $C_0C_1$.
The identity in (3) uses the oddness of $e_i$. The fixed and varying
parts are coprime. A prime common to two cyclotomic factors would
make $X_i$ a multiple root of $X^{e_i}+1$ modulo that prime. Primes
dividing $e_i$ are excluded by $T_0$, and every other root is simple.
Each varying factor is $O(K^{\phi(d)/e_i})$ by its degree. Finally
average over $t=T_0 z$ with $1\le z\le Z$. For primes above $P$
the two polynomials have at most $2D$ roots in all per prime since
their constant terms are 1. The reciprocal sum from varying factors
has mean at most $2D\sum_{q>P}q^{-2}+O(\log Z/Z)$. For sufficiently
large $P$ a positive fraction of the parameters have a contribution
below $\lambda/2$. This proves both requirements.

## 3. Joint inverse counts on short intervals

There is a constant $\rho>0$ such that for each of the sufficiently
large $K$ selected as above and every interval $J$ of $N\ge K^\theta$
consecutive $x$ within (2), any union $S_0\subseteq J$ of at most
$\rho N$ intervals satisfies

$$
 \#\{x\in S_0:\text{all five marks hold}\}
 \ \ge\ |S_0|/32-N/2048.                                         \tag{4}
$$

All five tested positions are inside the required ranges for large $K$.
For a site $z$ modulo $Q$, its mark asks whether the least positive
inverse of $2z$ is below $Q/2$. Indeed doubling this inverse gives an
even inverse of $z$ in the required range, with the converse obtained
by halving. Thus the five half-circle coordinates are
$(2z)^{-1}/Q$ modulo one, using the actual modular inverses.

Here is the cancellation estimate used for (4). Fix a finite frequency
bound and an error $\eta>0$. Given a nonzero vector of five bounded
integer frequencies, use the product of the corresponding complex
exponentials in the five coordinates. Set the weight to zero if any
denominator is a nonunit, even one with coefficient zero. Its sum on
$S_0$ has absolute value at most $\eta N$, on choosing the constants
in (3) and $\rho$ appropriately.

To prove this, first split the weight by CRT. For coprime $Q_1,Q_2$,
the phase $a/(Q_1Q_2)$ equals the sum of $aQ_2^{-1}/Q_1$ and
$aQ_1^{-1}/Q_2$ modulo 1, with inverses taken in the respective factors.
Unit exclusions split as well. The factor $g$ of $u$ contributes a
constant of absolute value one, since $n=b+2Mx$ and $(b,g)=1$.
Thus the nonconstant factors are the pairwise coprime moduli in (3).
For one label with a nonzero frequency retain its fixed $p^2=p_i^2$
and remove all other factors, at most $s$ of them.

For a factor $q$ being removed write the product as $A(x)B(x)$,
where $A$ is $q$-periodic, the support indicator is included in $B$
and both have absolute value $\le1$. Extend the formulas to all
integers. For fixed $H\ge 2$, translate by $jq$, $1\le j\le H$,
average and apply Cauchy–Schwarz. With expectations over $x\in J$,

$$
 |\mathbb E AB|\le 2Hq/N+
 \left(1/H+\max_{j\ne l}
      |\mathbb E B(x+jq)\overline{B(x+lq)}|\right)^{1/2}.          \tag{5}
$$

The first term bounds the translated endpoints of $J$. In the square,
the diagonal costs at most $1/H$. The remaining factors still split
by modulus with possibly more exclusions. Repeating leaves only
the $p^2$ component and an intersection of at most $2^s$ translates
of $S_0$. Each endpoint error is $o(1)$ by $q\le K^{\theta/2}$.

Let $C=5\cdot2^s$. At $p^2$ the phase is a sum of at most $C$
reciprocals of linear polynomials with unit slopes, multiplied by
integers. Its reduction as a rational function modulo $p$ has a
simple pole. Indeed one is present initially because the shifts within
a label are distinct, the frequency vector on this label is nonzero,
and the CRT multiplier is a unit. Take $p$ larger than $C,H$ and the
frequency bound. At every stage the two translations differ by a
nonzero residue modulo $p$. A difference of two translates has at most
simple poles. If it had none, the previous nonempty pole set would be
translation invariant, impossible for a set of fewer than $p$ residues.

For each allowed $a\bmod p$ we have
$R(a+pt)=R(a)+ptR'(a)\pmod{p^2}$ by expansion of the inverses.
The derivative is nonzero as a rational function by the pole, and
clearing squared denominators gives a nonzero polynomial of degree
at most $2C$. Hence the complete exponential sum over $p^2$ is
bounded by $2Cp$, as the sum over $0\le t<p$ vanishes except on the
at most $2C$ exceptional classes. Any excluded class contributes zero.

The final support intersected with $J$ is a union of at most
$2^s\rho N+1$ intervals, by counting possible left endpoints.
Splitting into complete periods and remainders gives a normalized
bound $2C/p+(2^s\rho+1/N)p^2$. First fix $H$ large and a tolerance
$\epsilon>0$ small enough that up to $s$ applications of
$z\mapsto(1/H+z)^{1/2}$ to $\epsilon$ are below $\eta/2$.
Then choose the designated primes large, then $\rho$ small relative
to both primes, finally $K$ large. This proves the cancellation claim.

For completeness, choose a continuous periodic function in $[0,1]$
supported inside $(0,1/2)$ with mean $\ge1/2-\nu$, using linear ramps.
Approximate it uniformly within $\nu$ by convolution with
$R^{-1}|\sum_{j=0}^{R-1}e^{2\pi i jx}|^2$. This kernel is nonnegative
of integral one, and its integral outside every fixed neighborhood of
zero tends to zero by the geometric sum formula. The approximation
has the same mean, values in $[0,1]$ and frequencies of magnitude
below $R$. Products of five approximations cost at most $5\nu$
pointwise. In $J$, nonunit denominators occur at most
$5\lambda N+O(\log K)$ times since each prime of $KV$ excludes at
most one residue per site and $g$ excludes none. Take the frequencies below $R$ in the preceding argument. The constant term
therefore gives a lower bound
$(1/2-\nu)^5(|S_0|-5\lambda N-O(\log K))$ when the bracket is
nonnegative, with zero a valid lower bound otherwise.
All nonconstant terms together cost at most $(2R)^5\eta N$.
Choose $\nu,\lambda$ small, then $R$, then $\eta$ small, so that the
combined losses are below $N/2048$ for large $K$. This proves (4).

## 4. Selecting the odd quotients

Put $G(x)=u/n+8n$ with $n=b+2Mx$. Throughout (2),
$2M\delta\le G'(x)\le4M\delta$. Choose $\delta>0$ small enough
that $4M\delta<\min(1/8,\rho/2)$. The values with $G(x)$ modulo two
in $[5/4,7/4]$ have odd quotient $\lfloor u/n\rfloor$. On the real
interval between the first and last integers of $J$ there are at
least $(2M\delta)N/4$ full periods in the image for large $N$.
In each period the desired subinterval has preimage length at least
$1/(8M\delta)$, hence contains at least $1/(16M\delta)$ integers.
This gives at least $N/32$ integers and at most $2M\delta N+2\le\rho N$
components. The size inequality follows throughout (2) for large $K$
since $u\ge(8-2\delta)n^2$. Applying (4) proves the claimed count
$N/(32\cdot32)-N/2048=N/2048$. Distinct $n$ give disjoint key bands
because consecutive eligible odd $n$ differ by at least two.

This only forces the witnesses. It does not forbid them. In particular
the column of a witness is not confined to the first few updates, and
the result alone does not establish a two-addition family.
