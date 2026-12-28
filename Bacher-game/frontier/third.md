# Why nearly one third of adjacent answers would have to differ

Consider [Roland Bacher's game](https://mathoverflow.net/questions/401753).
Write $\mathcal F$ for the existence of an infinite set of integers above
2 such that **any two** of them together with 1 and 2 form a good set.
Each of the 15 nonempty subsets of those four heaps must be losing for
the player to move. The original problem would also require checking
subsets involving three or more new heaps.

Our previous [one-quarter estimate](quarter.md) counted adjacent
marked sites. A pair of consecutive marks separated by an **odd**
distance still forces a change, even when there are unmarked sites in
between. The contributions from distances 1, 3, 5 and so on are
asymptotically bounded below by $1/4,1/16,1/64,\ldots$ on the rows
specified below. The edges counted for different gaps are disjoint.

## Theorem

For the losing outcome $P(x,y)$ on $1,2,x,y$, put

$$
 h=1+\lceil k/3\rceil,\qquad
 F_k(r)=[P(4k,4(2kh+r))],\qquad 1\le r<k .
$$

Let $V_k(a,n)$ count changes on the $n$ edges from $a$ to $a+n$,
without wraparound. Work with odd indices above a cutoff in a reduced
residue class modulo a positive odd integer.

**If $\mathcal F$ fails**, every such class contains a finer one $S$
with the following property. For each integer $D\ge2$ there is a
positive integer $m$ such that for each integer $M\ge1$, every
sufficiently large prime $p$ in $S$ and every integer $t\ge1$ give
a row $k=p^{mt+1}$ satisfying

$$
 \boxed{(3M+1)V_k(a,n)\ \ge\ M n}
 \qquad(a\ge1,\ a+n<k,\ n^D\ge k).
$$

The class and the exponent step can be fixed **before** choosing how
close the lower density should be to one third. The threshold on the
prime may depend on that choice. There are arbitrarily large primes in
the class. This does not assert a density of exactly one third for a
fixed prime or a bound for all rows.

For $D=2$ and $M=3$, failure of $\mathcal F$ would require at least
30% changes in every eligible interval on those rows. A sufficient
condition for $\mathcal F$ is that for each sufficiently large odd
prime $p$ and every $m\ge1$, some $t\ge1$ gives a whole row with
fewer than 30% changes. Even an upper bound from a [slice of the
preceding row](history.md) can certify that inequality. Establishing
the uniform upper bound remains open.

## Proof

**Which answers are forced.** By the [progression argument](prime-power-runs.md)
the failure of $\mathcal F$ gives the finer class $S$ without late
partners. In such a row $k\ge5$, mark a site when its inverse modulo
$k$ exists and its representative in $[1,k-1]$ is even. At a marked
site the [game reduction](PartnerMarks.lean) and [earlier sampling
time](QuickProbe.lean) force $F_k(r)=[r\text{ even}]$.

**Counting any fixed pattern.** Fix $d\ge1$, an integer $A\ge1$
and a specified bit pattern of length $L\ge2$. For $k=p^{jd+1}$,
$j\ge1$, and $n\ge p^{j+2}$, every interval $[a,a+n)$ has at least

$$
 \frac{A n}{(A+1)2^L}
$$

occurrences of the pattern of mark indicators wholly contained in
the interval, for all sufficiently large odd primes $p$. The threshold
is uniform in $a,j,n$. The proof of [this estimate](PatternCount.lean)
does not assume randomness of the game.

1. Translate the start $r$ by $2p^j u$ where $u$ is the sum of $d$
   independent uniform digits in $[0,p)$. Reserve $L+2p^jdp$ places
   at the right and use full periods of length $p$ for the remaining
   starts. For a fixed frequency cutoff $H$ exclude all $r$ for which
   some $r+i$ is a multiple of $p$, or for which a nonzero vector of
   integers $|c_i|\le H$ has

$$
 \sum_{i=0}^{L-1} c_i
 \prod_{\substack{0\le v<L\\v\ne i}}(r+v)^{d+1}=0\pmod p .
$$

For $p\ge L$ and $p>H$ the polynomial is nonzero by evaluation at
$-i$ for any $c_i\ne0$. The [root bound](BlockRoots.lean) thus loses
at most $L+(2H+1)^L L(d+1)$ residues per period. Including the
margin and unfinished period, [BlockCount](BlockCount.lean) retains
at least $(2A+1)n/(2A+2)$ starts.

2. For the translated sites $x_i=r+2p^j u+i$ put
   $z_i=\exp(2\pi\mathrm i\, (2x_i)^{-1}/k)$ using the inverse modulo
   $k$. Then $\operatorname{Im} z_i>0$ gives a mark and
   $\operatorname{Im} z_i<0$ excludes one. The [mixed difference
   calculation](BlockGrade.lean) with the nonzero leading coefficient
   from step 1 gives an absolute [mean](BlockMean.lean) at most
   $1/K$ for every retained nonconstant character $\prod_i z_i^{c_i}$,
   once $p$ is large enough in terms of the fixed parameters.

3. Orient $x'_i=\pm\operatorname{Im}z_i$ so positive means the
   requested sign. Starting with $f_0(x)=x$, iterate
   $f_{\ell+1}=(3f_\ell-f_\ell^3)/2$. As in the
   [two-coordinate argument](quarter.md), each $f_\ell$ is odd,
   is bounded by 1 in absolute value on $[-1,1]$ and satisfies
   $1-f_\ell(x)\le(1-x^2)^\ell$ on $[0,1]$. Hence

$$
 \prod_i(1+f_\ell(x'_i))\le
 2^L\left([\text{all } x'_i>0]+\sum_i(1-(x'_i)^2)^\ell\right).
$$

Indeed, if a sign fails, use the corresponding factor and bound the
others by 2. The product on the left has constant Fourier coefficient
1, since the odd terms have no zero frequency and use separate
coordinates. Each boundary term inside the sum has constant coefficient
$\binom{2\ell}{\ell}/4^\ell\le1/\sqrt{\ell+1}$. First make the
total contribution of the boundary constants at most $1/(2(2A+1))$.
Choose $H$ covering the remaining finite spectrum and $K$ large enough
for the same error bound on the nonconstant part. Thus the probability
of all the required signs is at least $2A/((2A+1)2^L)$.
See [Orthant](Orthant.lean) and [BlockProbability](BlockProbability.lean).

4. For each digit sum the translation is injective. Average the number
   of successful translated starts and multiply the fractions from
   steps 1 and 3 to obtain the claimed estimate.

**Disjoint odd gaps.** For $g=0,\ldots,h_0-1$ apply the estimate
to a 1, then $2g$ zeros, then a 1. The two consecutive marks are
$2g+1$ edges apart, so their forced answers differ. The intervals of
edges of distinct such pairs are disjoint, including when they share
an endpoint. [OddGaps](OddGaps.lean) and [SumGaps](SumGaps.lean)
therefore give

$$
 V_k(a,n)\ \ge\ \frac{A n}{A+1}
       \sum_{g=0}^{h_0-1}\frac1{4^{g+1}}
 =\frac{A n}{A+1}\frac{1-4^{-h_0}}{3}.
$$

Take $A=6M+1$ and $4^{h_0}\ge A$. This proves the claimed inequality
for $n\ge p^{j+2}$ by using only finitely many patterns.

**Keeping the class and interval length.** If $S$ has modulus $s$,
choose $d=D+1$, $q=\varphi(s)(2D+1)$ and $m=qd$. For $j=qt$,
Euler's theorem keeps $p^{jd+1}$ in $S$. Also $(j+2)D<jd+1$,
so $n^D\ge k$ gives the needed length.

## Verification and credit

[ThirdLower](ThirdLower.lean) proves the change estimate for any
sequence obeying the forced-site rule. [ThirdGame](ThirdGame.lean)
proves the game statements under the names `perClass`,
`nearThird` and `family_from_class`, with two consequences for
the preceding-row bound. See the [axiom audit](third-axioms.txt)
and [replay instructions](README.md#verification-and-replay).
The [earlier notes](quarter.md) give the number-theoretic background
and [game credits](earlier-rows.md). Work by gitfalconhub with Codex
and independent agent checks. No priority claim is made.
