# One long constant stretch would suffice

A sufficient condition for the infinite pair-compatibility problem in
[Bacher's game](https://mathoverflow.net/questions/401753) is that
selected rows each have **one** long constant stretch. No upper
bound on the whole row's number of changes is needed for this test.

The implication is proved. The required growth of constant stretches
is still a conjectural step. Even proving pair compatibility would
leave sets with three or more additions to be handled.

## Exact statement

Let $\mathcal F$ mean there is an infinite increasing sequence of
integers above 2 such that any two terms, together with 1 and 2,
form a good set. All 15 nonempty subsets of each four-element set
must be losing for the player to move. Write
$P(x,y)$ for the losing predicate of the position $1,2,x,y$ and put

$$
 h=1+\lceil k/3\rceil,\qquad
 F_k(r)=[P(4k,4(2kh+r))],\quad 1\le r<k .
$$

Let $G_k$ be the longest constant run and $V_k$ the number of changes
on the $k-2$ adjacent pairs. There is no wraparound edge.

**If $\mathcal F$ fails**, then for every positive integer $D$
and arbitrarily large odd primes $p$ there is a positive integer $m$
such that for **every** $t\ge1$ the row $k=p^{mt+1}$ has an integer
$w>1$ satisfying

$$
 w^D<k,\qquad G_k<w,\qquad k-1\le(V_k+1)(w-1).
$$

Here $m$ can depend on $p$ and $D$. In fact every interval of $w$
sites contains both answers. For any consecutive interval $I$ of
$\ell$ sites in this row with $V_I$ changes, we have

$$
 \ell\le(V_I+1)(w-1),\qquad \ell^D < k(V_I+1)^D.
$$

**Sufficient game-side targets.** Fix one positive integer $D$. For
every sufficiently large prime $p$ and every $m>0$, it would suffice
to find just one $t>0$ with $k=p^{mt+1}$ and $G_k^D\ge k$. A second
formulation uses any interval with $\ell^D\ge k(V_I+1)^D$ on that row.
For example, $D=100$ is allowed. The constants in the proof become
very large. These are asymptotic criteria.

There is also a test using [exceptional sites](window-cost.md). In the
first $k-h$ sites let $C$ be the sum of edge costs using any earlier
cut. Then $V_I+1\le C+3$. It suffices to find a suitable interval with
$\ell^D\ge k(C+3)^D$ under the same quantifiers.

## Proof of the obstruction

1. The [partner argument](Partners.lean) shows that failure of
   $\mathcal F$ forces a whole reduced progression of odd indices
   without late partners. Write the progression as a lower bound
   and a unit residue modulo an odd $M$, restricted to odd indices.
   At any site $r$ coprime to $k$ whose inverse in $1,\ldots,k-1$
   is even, the [marked-site theorem](PartnerMarks.lean) and
   [earlier observation identity](QuickProbe.lean) then force
   $F_k(r)=[r\text{ even}]$. This implication uses the game rules.
   The rest of the argument produces these sites.

2. Take $d=D+1$. Choose a sufficiently large prime $p$ on the
   progression by Dirichlet's theorem. For
   $j=\varphi(M)(2D+1)t$ and $t\ge1$, Euler's theorem keeps
   $k=p^{jd+1}$ on the same progression. Set $w=p^{j+2}$.
   Since $(j+2)D<jd+1$, this gives $w^D<k$. We will use
   $p>2d+4$ and $p>B(d,4)$, where $B(0,m)=m$ and
   $B(n+1,m)=\max(2m^2,B(n,2m^2))$.

3. Start anywhere at $a$ and choose a parity. Among the first four
   integers from $a$, choose $c$ of that parity with $p\nmid c$.
   Consider $R_s=c+2p^j s$ for $0\le s\le dp$.
   These all lie in $[a,a+w)$ and have the chosen parity. Modulo
   $k$ let $b=(2c)^{-1}$. A finite geometric expansion gives

$$
 f(s)=(2R_s)^{-1}=b\sum_{i=0}^{d}(-4p^j b s)^i\pmod k.
$$

The next power vanishes because $j(d+1)\ge jd+1$. The leading
coefficient $z=b(-4p^j b)^d$ is nonzero and $pz=0$ in this ring.

4. Put $Z_s=\exp(2\pi i f(s)/k)$, using the canonical residue.
   Average at $s=x_1+\cdots+x_d$ for independent uniform digits
   $0\le x_i<p$. **This is a weighted average on the span**, and
   no uniform distribution of digit sums is assumed. Its norm is
   at most $1/m$ when $p>B(d,m)$. At degree 1 the sum is zero by
   a geometric series. For a higher degree, Cauchy–Schwarz in the
   remaining digits bounds the squared norm by the average of the
   real parts of the means for differences $f(s+x)-f(s+y)$.
   The diagonal contributes $1/p$. For distinct digits the degree
   drops by one and the leading coefficient becomes $d(x-y)z$,
   still of additive order $p$. Apply induction with $2m^2$ to get
   at most $1/p+1/(2m^2)\le 1/m^2$ in total. The same proof
   works for $2f$, since $p$ is odd.

5. For $m=4$ both $|\mathbb E Z|$ and $|\mathbb E Z^2|$ are at most
   $1/4$. If all imaginary parts were nonpositive, then
   $\operatorname{Re}(Z^2)=1-2\operatorname{Im}(Z)^2
   \ge 1+2\operatorname{Im}(Z)$. Averaging would give
   $\operatorname{Re}\mathbb E Z^2\ge1/2$. Thus some $f(s)$
   lies strictly between 0 and $k/2$. Twice this residue is the
   even canonical inverse of $R_s$. Doing this for both parities
   gives both answers in every $w$-site interval.

6. A row or subinterval with $v$ changes has $v+1$ runs. Each run
   has length at most $w-1$. This gives the two variation bounds
   and the sufficient criteria.

## Fixing the exponent first

A different test follows from the same proof with $j=1$. Suppose
that for each positive integer $M$ there exists a positive multiple
$d$ of $M$ such that for **every** sufficiently large odd prime $p$
the row $k=p^{d+1}$ has $p^3$ consecutive identical answers. The
prime threshold may depend on $d$. This too implies $\mathcal F$.

Indeed, under failure choose the empty progression from step 1.
Take $M$ here to be the totient of its odd modulus and choose $d$
as in the test. For every sufficiently large prime $p$ in the
progression, $p^{d+1}$ is in it too. Steps 3 through 5 with $j=1$
give both answers on every interval of $p^3$ sites. The prime can
be chosen above both thresholds. For example, it would suffice to
prove this test for $d=N!$ for an unbounded sequence of $N$.

## Finite check, separate from the proof

The direct legal-move program in [twin_moves.cpp](twin_moves.cpp)
gives $10000G_k^2\ge16129k$ for $50\le k\le1760$.
The smallest ratio in this range is at $k=273$.
These observations describe a finite sample. They cannot test the
very large prime thresholds in the proof.

```sh
c++ -O3 -std=c++17 twin_moves.cpp -o twin_moves
./twin_moves 1760 > words.txt
python3 - <<'PY'
from fractions import Fraction
from itertools import groupby
with open('words.txt') as f:
    rows = {int(k): w for k, w in map(str.split, f)}
assert set(rows) == set(range(5, 1761))
assert all(len(w) == k-1 and set(w) <= {'0', '1'} for k, w in rows.items())
def longest(w):
    return max(sum(1 for _ in g) for _, g in groupby(w))
data = [(Fraction(longest(rows[k])**2, k), k) for k in range(50, 1761)]
ratio, index = min(data)
assert ratio >= Fraction(16129, 10000) and index == 273
print(ratio, index)
PY
```

## Verification and attribution

* [PolyGrade](PolyGrade.lean) and [BoxOrder](BoxOrder.lean) prove
  the finite expansion, differencing rule and leading order.
* [DigitPool](DigitPool.lean), [Semicircle](Semicircle.lean) and
  [BoxBound](BoxBound.lean) prove the two mean estimates and the
  upper semicircle hit. [EveryWindow](EveryWindow.lean) converts it
  into a site of either input parity.
* [RunBound](RunBound.lean), [PowerRows](PowerRows.lean) and
  [PowerWindow](PowerWindow.lean) give the game implications
  `BCert.Row12.Powers.thin`, `family_of_plateaux`,
  `family_of_sparse` and `cheap`. [PowerSlice](PowerSlice.lean)
  proves `slice` and `family_of_cubes` for the second test. See the
  [axiom report](window-axioms.txt) and
  [replay instructions](README.md#verification-and-replay).

This is AI-assisted work by gitfalconhub using Codex with independent
agent checks. For the game background see
[the prior reductions and credits](earlier-rows.md), including Ho2ru,
UlteriorAI and Sudharsan Rajendiran. For related methods see
[Maxim A. Korolev on short Kloosterman sums](https://arxiv.org/abs/1604.02300)
for modular reciprocal expansions, and
[Todd Cochrane, Andrew Granville and Junren Zheng](https://arxiv.org/abs/2601.10927)
for mixed sums of rational functions with smooth moduli. The short-window
calculation here is proved in Lean by finite differences and digit
averaging without assuming an analytic exponential-sum estimate.
No priority claim is made.
