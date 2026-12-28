# Almost one quarter of the edges in every long interval

A sharper conditional test for [Roland Bacher’s game](https://mathoverflow.net/questions/401753).
The earlier [one-in-22 bound](frequency.md) used two harmonics in each
coordinate. Allowing an arbitrary finite number gets the bound as close
to one quarter as desired. The interval need only have a fixed positive
power of the row length.

Write $\mathcal F$ for the following assertion. There are infinitely
many distinct integers above 2 such that **any two** of them together
with 1 and 2 form a good set. Every one of the 15 nonempty subsets of
that four-element set must be losing for the player to move. The original
infinite-set problem also asks about subsets containing three or more
additions.

## Statement

Let $P(x,y)$ denote the losing outcome on heaps $1,2,x,y$ and set

$$
 h=1+\lceil k/3\rceil,\qquad
 F_k(r)=[P(4k,4(2kh+r))],\qquad 1\le r<k.
$$

Let $V_k(a,n)$ count changes of $F_k$ on the **n edges** between sites
$a$ and $a+n$, with no wraparound.

**Theorem.** Suppose $\mathcal F$ fails. Fix integers $D\ge2$ and
$M\ge1$. There are arbitrarily large odd primes $p$ for which some
positive integer $m$ has the following property. For every $t\ge1$,
put $k=p^{mt+1}$. Every interval with $a\ge1$, $a+n<k$ and
$n^D\ge k$ satisfies

$$
 \boxed{(4M+1)V_k(a,n)\ge M n.}
$$

The constant $M/(4M+1)$ can be made larger than any prescribed
number below $1/4$. The prime and the step $m$ may depend on $D,M$.
No claim of an exact quarter at a fixed prime is needed.

For instance take $M=6,D=2$. To prove $\mathcal F$ it would be
enough to show that for each sufficiently large odd prime $p$ and
each positive $m$, **one** exponent $mt+1$ admits **one** interval
with $n^2\ge k$ and $25V_k(a,n)<6n$. Even the whole word is eligible.
The uniform game-side estimate is still open.

## Proof

1. If $\mathcal F$ fails, the [progression argument](prime-power-runs.md)
   supplies a reduced class of odd rows with no late partner. At such a
   row $k$, the [mark calculation](PartnerMarks.lean) gives
   $F_k(r)=[r\text{ even}]$ at every site with even canonical inverse
   modulo $k$. Two consecutive even inverses therefore force a change.

2. Fix $d=D+1$ and consider $k=p^{jd+1}$. For an interval of $n\ge p^{j+2}$
   edges use the translations $r\mapsto r+2p^j t$, where here $t$ is
   the sum of $d$ independent uniform digits from $0$ to $p-1$.
   Reserve the right margin $2p^j dp$ and discard the last incomplete
   group of $p$ starts. For a finite cutoff $H$, retain only unit pairs
   on which every nonzero integer pair $(a,b)$ with both coordinates
   of absolute value at most $H$ satisfies
   $a(r+1)^{d+1}+br^{d+1}\ne0\bmod p$.
   For fixed $d,H$ only a bounded number of residues per period are
   lost, by the polynomial root bound. For sufficiently large $p$,
   [WideCount](WideCount.lean) retains a fraction at least
   $(8M+1)/(8M+2)$ uniformly in $j$ and the interval location.

3. Take $z,w$ on the unit circle given by the standard additive
   character modulo $k$ at the inverses of twice the two translated
   sites. A positive imaginary part means an even canonical inverse
   of the site. The [mixed difference estimate](MixGrade.lean) gives
   a uniform bound $1/K$ on the mean of every retained nonconstant
   character $z^a w^b$ once $p$ is sufficiently large in terms of
   $d,K$. We may choose $H,K$ first, independent of $j$ and the start.

4. To convert this finite estimate into a sharp fraction, start at
   $f_0(x)=x$ and iterate $f_{l+1}=(3f_l-f_l^3)/2$. Each $f_l$
   is odd and maps $[-1,1]$ to itself. On $[0,1]$ it is at least
   $x$ and $1-f_l(x)\le(1-x^2)^l$. This follows by factoring
   $1-f_{l+1}=(1-f_l)^2(2+f_l)/2$.
   With $x=\operatorname{Im}z$, $y=\operatorname{Im}w$ this gives

$$
 (1+f_l(x))(1+f_l(y))
 \le 4[x>0,\ y>0]+2(1-x^2)^l+2(1-y^2)^l.
$$

The left side has constant Fourier coefficient 1, since the two
odd polynomials use odd frequencies in separate coordinates.
Each boundary term before its factor of 2 has constant coefficient
$c_l=\binom{2l}{l}/4^l$ by expanding $((z+z^{-1})/2)^{2l}$ or its
counterpart in $w$. The elementary recurrence gives
$(l+1)c_l^2\le1$. Subtract the boundary terms and the resulting
constant $1-4c_l$. What remains is a finite linear combination of
nonconstant characters.

Choose $A=2M$ and $\varepsilon=1/(4A+1)$. First take $l$ so that
$c_l\le\varepsilon/8$. Then choose the finite frequency cutoff $H$
and accuracy $1/K$ so the remaining mean has absolute value at most
$\varepsilon/2$. Thus the probability of two positive imaginary parts
is at least $(1-\varepsilon)/4=A/(4A+1)$.
[Quadrant](Quadrant.lean) proves this for the open semicircles,
including the treatment of their boundary points.

5. For each digit sum, translation is injective. Summing the successful
   events over retained starts and averaging gives at least

$$
 n\,\frac{8M+1}{8M+2}\,\frac{2M}{8M+1}
 =n\,\frac M{4M+1}
$$

distinct edges in the interval. Choose the large prime in the
class from step 1. For class modulus $s$, set
$q=\varphi(s)(2D+1)$ and $m=qd$. For every $t\ge1$ take $j=qt$.
Euler’s theorem keeps the power in the class and $(j+2)D<jd+1$,
so $n^D\ge k$ implies the needed $n\ge p^{j+2}$.

## A separate finite check

In the direct game sample every whole row from $k=35$ through
$1760$ fell strictly below 24%. Among rows $50$ through $1760$
the largest fraction was $23/114$ at $k=116$. These are observations
on ordinary outcomes. They cannot verify a conclusion about all
sufficiently large prime powers.

Run the [direct-move program](twin_moves.cpp) and check its output
with the following commands.

```sh
c++ -O3 -std=c++17 twin_moves.cpp -o twin_moves
./twin_moves 1760 > words.txt
python3 - <<'PY'
from fractions import Fraction
from pathlib import Path
rows = {int(k): z for k,z in map(str.split, Path('words.txt').read_text().splitlines())}
assert sorted(rows) == list(range(5,1761))
def changes(z):
    return sum(x != y for x,y in zip(z,z[1:]))
assert all(len(z)==k-1 and set(z)<={'0','1'} for k,z in rows.items())
assert all(25*changes(z)<6*(k-2) for k,z in rows.items() if k>=35)
peak = max((Fraction(changes(z),k-2),k) for k,z in rows.items() if k>=50)
assert peak == (Fraction(23,114),116)
print(peak)
PY
```

## Verification and context

* [QuarterGame](QuarterGame.lean) proves `nearQuarter`,
  `family_of_gap` and two consequences for the
  [game-side bounds](selector.md). [QuarterPairs](QuarterPairs.lean)
  gives the underlying interval theorem for even modular inverses.
* [Modes](Modes.lean), [ModeLimit](ModeLimit.lean),
  [SmoothGate](SmoothGate.lean), [GateModes](GateModes.lean),
  [ArcMoment](ArcMoment.lean) and [ArcModes](ArcModes.lean) establish
  the approximation and its Fourier support. [WideBases](WideBases.lean)
  and [GeneralMass](GeneralMass.lean) handle the exceptional bases
  and the translated counts. See the [axiom reports](quarter-axioms.txt)
  and [replay instructions](README.md#verification-and-replay).
* The number-theoretic background includes
  [Korolev on powerful moduli](https://arxiv.org/abs/1604.02300),
  [Shen on short intervals](https://arxiv.org/abs/2607.07710) and
  [Lelis and Punch on consecutive Lehmer numbers](https://arxiv.org/abs/2612.32014).
  The test here uses two even inverses. See the
  [earlier game credits](earlier-rows.md). AI-assisted work by
  gitfalconhub with Codex and independent agent checks. No priority
  claim is made.
