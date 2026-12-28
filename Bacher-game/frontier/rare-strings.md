# An exponential test using odd sites

Six ones on successive odd sites already give useful information
about [Bacher's game](https://mathoverflow.net/questions/401753).
The even answers between them can be arbitrary.

Let $P(x,y)$ mean that the player to move loses on heaps $1,2,x,y$.
Use $k\ge5$, $i=2k$, $T=2(1+\lceil k/3\rceil)$ and

$$
 F_k(r)=P(2i,2(it+2r))\big|_{t=T},\qquad 1\le r<k.
$$

An infinite pair family means infinitely many distinct integers above 2
such that adding **any two** of them to $\{1,2\}$ gives a set whose
15 nonempty subsets all lose. This would be a step toward Bacher's
infinite set. It does not check subsets with three or more additions.

## What would suffice

Fix an interval $[a,a+2n)$ inside the word. Write $R_h$ for the
number of odd starts $r$ in it with $r+2h\le a+2n$ and
$F_k(r+2u)=1$ for all $0\le u<h$. Count overlapping starts.
Requiring the full $2h$-site block fixes the right endpoint convention.

Here is an example of the [sufficient condition](RareGame.lean).
For every sufficiently large odd prime $p$ and every positive integer
$m$, find a positive $t$ such that $k=p^{mt+1}$ has some interval with

$$
 (2n)^2\ge k \quad\text{and}\quad 6401R_6>101n.
$$

Then an infinite pair family exists. That requires just over 1.57%
of the $n$ odd sites to start such a string. One may replace $R_6$
by the number of these starts certified by any [strip test](narrow-strips.md),
since every certified one is genuine. We have **not** proved that
suitable intervals always exist.

## Why the threshold decreases exponentially

[The change estimate](third.md) uses a property forced by the absence
of an infinite pair family. In a suitable finer reduced class of odd
indices a marked site must have answer $[r\text{ even}]$. A site is
marked if it is a unit modulo $k$ with even least nonnegative inverse.
In particular, every odd site with answer one must be unmarked.

Consider all binary mark patterns of length $L\ge2$ starting on a
fixed parity and fitting in $[a,a+2n)$. For fixed $d\ge1$ and $A\ge0$,
on powers $k=p^{jd+1}$ with $j\ge1$, $2n\ge p^{j+2}$ and
sufficiently large odd prime $p$, each pattern has at least
$An/((A+1)2^L)$ starts by [the parity count](ParityPatterns.lean).
Take a common threshold for the finitely many patterns.
For any collection $S$ of them, its complement uses disjoint starts.
Out of at most $n$ starts there remain at most

$$
 n-(2^L-|S|)\frac{An}{(A+1)2^L}
 =\frac{2^L+A|S|}{(A+1)2^L}n
$$

for $S$. [PatternCap](PatternCap.lean) proves this for every $S$
at once. The bound allows unused starts near the right end.

Take $L=2h$ and odd starts. The required absence of marks on all
even offsets leaves at most $2^h$ possible patterns, by projecting
onto the odd offsets. Substituting $A=K2^h$ gives

$$
 (K2^h+1) R_h \le (K+1)n.
$$

See [PairMask](PairMask.lean), [MaskClaims](MaskClaims.lean) and
[OddTally](OddTally.lean). This is a deterministic counting argument.
No independence assumption about game outcomes is needed.

In [RareGame](RareGame.lean), `rareClass` gives the precise order of choices.
Assuming no infinite pair family, within any given reduced odd course
one can choose a finer course. For each $D$ one then chooses a step
$m>0$. For **each** $h\ge1,K\ge0$ there is a prime threshold.
For every prime above it in the finer course and every $t\ge1$ the
displayed bound holds on every interval with $(2n)^D\ge k=p^{mt+1}$.
The step $m$ is chosen before $h,K$. The proof takes $d=D+1$
and $j$ a multiple of the totient of the finer odd modulus, large
enough that $(p^{j+2})^D<k$. This preserves the course and supplies
the length needed for the pattern estimate. The sufficient condition
uses $D=2,h=6,K=100$ and contradicts that conclusion.
The [companion note](propagation.md) explains how to certify strings
and charge interruptions without reading the answer row.

## Independent finite check

We used the first $2\lfloor(k-1)/2\rfloor$ sites in each row from 5
through 1760. The table gives the **last failing row** for the strict
test $(K2^h+1)R_h>(K+1)n$ in that finite range. It includes composite
rows and does not predict the asymptotic threshold.

| $h$ | $K$ | Budget 1 | Budget 11 | Ordinary answers |
|---|---|---|---|---|
| 6 | 1 | 392 | 44 | 44 |
| 6 | 100 | 284 | 44 | 44 |
| 10 | 1 | 485 | 284 | 284 |
| 10 | 100 | 485 | 284 | 284 |

At $k=392$, the three counts for $h=6$ are 4, 34, 45 out of
195 odd sites. At $k=1760$ they are 232, 331, 368 out of 879.
The [counting script](odd_starts.py) compares individual starts
with the sum over maximal constant runs on odd sites. It uses the
[ordinary move checker](strip_check.cpp) from the earlier release.

```sh
c++ -O3 -std=c++17 strip_check.cpp -o strip_check
./strip_check 1760 > strips.txt
python3 odd_starts.py strips.txt
```

See [axiom reports](strings-axioms.txt) and
[replay instructions](README.md#verification-and-replay).
The numerical table is separate from the Lean proofs. See the
[earlier game work](earlier-rows.md) and [arithmetic context](quarter.md)
for sources. Work by gitfalconhub with Codex and independent agent
checks. No priority claim is made.
