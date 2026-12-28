# A positive fraction of changes in every long enough interval

The [constant-run test](prime-power-runs.md) has a stronger form.
A few changes are allowed. This is a conditional obstruction for
pairs in [Roland Bacher's game](https://mathoverflow.net/questions/401753).

Write $\mathcal F$ for infinitely many distinct integers above 2 such
that adjoining any two of them to $\{1,2\}$ gives a good four-element
set. All 15 nonempty subsets of each such set must be losing for the
player to move. Let $P(x,y)$ mean losing on $1,2,x,y$ and set

$$
 F_k(r)=[P(4k,4(2k(1+\lceil k/3\rceil)+r))],\qquad 1\le r<k.
$$

Count $V_k(a,n)$ on the **$n$ edges** between the $n+1$ consecutive
sites $a,\ldots,a+n$. There is no wraparound.

## The result

Suppose $\mathcal F$ fails. For every fixed integer $D\ge2$ there
are arbitrarily large odd primes $p$ with a positive integer $m$
such that, for every $t\ge1$ and $k=p^{mt+1}$,

$$
 1\le a,\qquad a+n<k,\qquad n^D\ge k
 \quad\Longrightarrow\quad
 22 V_k(a,n)\ge n .
$$

So one way to prove $\mathcal F$ would be to choose any fixed
$D\ge2$ and, for every sufficiently large prime $p$ and every
$m\ge1$, find just one such exponent and one interval with
$22 V_k(a,n)< n$. The proof below gives the implication. The
existence of these intervals remains open.

There is a game-side test before counting the final edges. Within
the first $k-1-\lceil k/3\rceil$ sites let $C$ be the
[exceptional edge cost](window-cost.md) with any admissible cut.
The same negative hypothesis would require $22(C+2)\ge n$ on
the indicated intervals. The endpoint allowance is included here.

## Proof

### From a pair of inverses to a change

Assume an odd row $k$ has no [late partner](partners.md).
At any site $r$ with an even canonical inverse modulo $k$, the
[marked-site calculation](PartnerMarks.lean) forces
$F_k(r)=[r\text{ even}]$. Two adjacent sites with even inverses
therefore force a change. We count such pairs.

Fix $j,d\ge1$, let $k=p^{jd+1}$, and assume
$p>\max(8192(d+1),B(d,2048))$, with $B$ as in the
[prime-power proof](prime-power-runs.md).
Take $n\ge p^{j+2}$. For an edge starting at $r$ in $[a,a+n)$
consider the simultaneous shifts of its endpoints by $2p^j t$,
where $t$ is the sum of $d$ independent uniform digits in
$\{0,\ldots,p-1\}$. The shift is at most $L=2p^j dp$.

### Choosing the starts

Discard the last $L$ starts and the final incomplete group of $p$
starts. In each full group retain $r$ only when both $r,r+1$ are units
and for every pair of integers $A,B$ in $[-2,2]$, not both zero,

$$
 A(r+1)^{d+1}+B r^{d+1}\ne0\pmod p .
$$

For a fixed nonzero pair the polynomial is nonzero by evaluating
at $0$ or $-1$. Its degree is at most $d+1$. There are at most
$27(d+1)$ excluded starts in any complete group, even counting the
two unit exceptions separately. Each of the three losses costs at
most $n/200$ by the size assumptions. The retained set $S$ thus
satisfies $65n\le66|S|$.

### A two-coordinate estimate

For each retained $r$, take $f(t)=(2(r+2p^j t))^{-1}\bmod k$ and
the analogous $g(t)$ at $r+1$. Let $Z=\exp(2\pi i f/k)$ and
$W=\exp(2\pi i g/k)$. The leading coefficient $z_r$ of the
degree-$d$ expansion satisfies

$$
 z_r r^{d+1}=p^{jd}(-2)^d 2^{-1}\pmod k .
$$

Multiplying $A z_r+B z_{r+1}$ by $r^{d+1}(r+1)^{d+1}$ and using
the exclusion above shows that each mixed coefficient still has
additive order $p$. The [finite-difference estimate](BoxBound.lean)
applied to $Af+Bg$ now gives
$|\mathbb E Z^A W^B|\le1/2048$ for all the indicated pairs.
This is an estimate for the digit average. It does not assume
independence of $Z$ and $W$.

Set $x=\operatorname{Im}Z$, $y=\operatorname{Im}W$ and consider

$$
 H(x,y)=(x+y+3xy-1)(1+x)(1+y).
$$

On $[-1,1]^2$ this is at most 16. It is nonpositive if either
coordinate is nonpositive, by checking the bilinear first factor
at the four corners of each relevant rectangle. Expanding gives
$-1+x^2+y^2+4xy+4xy^2+4x^2y+3x^2y^2$. The constant Fourier
term is $3/4$. In each of the six nonconstant monomials the sum
of absolute Fourier coefficients is at most 1 before the displayed
multipliers, since $x=(Z-Z^{-1})/(2i)$ and likewise for $y$.
Thus

$$
 \mathbb E H\ge\frac34-\frac{17}{2048}\ge\frac{48}{65},
 \qquad
 \Pr(x>0,\ y>0)\ge\frac{3}{65}.
$$

A positive imaginary part puts the corresponding modular inverse
in the open lower half of the residue range. Doubling it gives an
even canonical inverse of the corresponding endpoint.

### Turning the average into edges

For each fixed digit sum $t$, all successful starts translate
injectively to changing edges inside $[a,a+n)$. Summing over starts
and averaging over $t$ gives

$$
 V_k(a,n)\ge\frac{3}{65}|S|\ge\frac{3}{66}n=\frac{n}{22}.
$$

Finally, failure of $\mathcal F$ gives an odd reduced progression
without late partners. Choose $d=D+1$ and a sufficiently large prime
$p$ there. If the odd modulus is $M$, put
$j=\varphi(M)(2D+1)t$ with $t\ge1$. As in
[the earlier argument](prime-power-runs.md), all these powers
$k=p^{jd+1}$ remain on the progression and $(p^{j+2})^D<k$.
Thus $n^D\ge k$ is enough for the length assumption above,
and $m=\varphi(M)(2D+1)d$ gives the claimed exponent progression.

## A finite check of the open direction

In every row $50\le k\le1760$ we found at least one interval with
$n=\lfloor k/11\rfloor$ edges and $22V_k(a,n)<n$.
For example, at $k=257$ a stretch with 23 edges has just one
change. This sample does not establish a growth rate. Even the
condition $n^D\ge k$ needs to be checked separately when applying
the theorem. A bound on one chosen interval is different from a
bound at every location.

Run this in the same directory as [twin_moves.cpp](twin_moves.cpp),
which uses the original game moves.

```sh
c++ -O3 -std=c++17 twin_moves.cpp -o twin_moves
./twin_moves 1760 > words.txt
python3 - <<'PY'
from itertools import accumulate
with open('words.txt') as f:
    rows = {int(k): w for k, w in map(str.split, f)}
assert set(rows) == set(range(5, 1761))
assert all(len(w) == k-1 and set(w) <= {'0', '1'} for k, w in rows.items())
def minimum(w, n):
    pref = [0, *accumulate(x != y for x, y in zip(w, w[1:]))]
    return min((pref[i+n]-pref[i], i+1) for i in range(len(w)-n))
tested = 0
for k in range(50, 1761):
    n = k//11
    changes, start = minimum(rows[k], n)
    assert start+n < k and 22*changes < n
    assert sum(rows[k][r-1] != rows[k][r] for r in range(start,start+n)) == changes
    if k == 257:
        assert (n, changes) == (23, 1)
        print(k, start, n, changes)
    tested += 1
print(tested)
PY
```

## Formal statements and context

* [BadBases](BadBases.lean) and [SafeCount](SafeCount.lean) count
  eligible translated starts. [MixGrade](MixGrade.lean) and
  [PairMeans](PairMeans.lean) establish the mixed estimates.
* [TwoHeights](TwoHeights.lean) proves the bivariate inequality.
  [SlideMass](SlideMass.lean) and [ManyPairs](ManyPairs.lean)
  turn the digit average into an interval count.
* [Frequency](Frequency.lean) proves `BCert.Row12.Powers.manyChanges`,
  `frequency`, `family_of_few` and `fromCharge` on the ordinary
  game. See the [axiom reports](frequency-axioms.txt) and
  [replay instructions](README.md#verification-and-replay).

The number-theoretic background includes
[Korolev's reciprocal expansion for powerful moduli](https://arxiv.org/abs/1604.02300),
[Shen's short-interval parity question](https://arxiv.org/abs/2607.07710)
and [Lelis and Punch on consecutive Lehmer numbers](https://arxiv.org/abs/2612.32014).
Our test asks for two even inverses. Since adjacent inputs have
opposite parity, exactly one of these inputs then has parity opposite
to its inverse. For game credits see [earlier rows](earlier-rows.md)
and [the variation argument](variation.md). This is AI-assisted work
by gitfalconhub with Codex and independent agent checks. We make no
priority claim. Even establishing $\mathcal F$ would leave subsets
containing three or more additions to be handled separately.
