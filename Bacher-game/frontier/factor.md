# A restriction on the periods of all successful additions

In [Bacher’s game](https://mathoverflow.net/questions/401753) let $S$ be any finite set of positive starting numbers. A fresh positive $x$ succeeds if every nonempty subset of $S\cup\{x\}$ is a loss for the player to move. Suppose infinitely many $x$ succeed, and let $p$ be any positive eventual period of the success indicator.

**For every $a\in S$, one has $2a\mid 3p$.** Equivalently, the least common multiple of the doubled starting numbers divides $3p$. If no starting number is divisible by 3, this least common multiple divides $p$ itself.

There is no bound on the size of $S$ or its members. This gives a necessary test. It does not say that any proposed period works, or that individually successful numbers can be added together. [LiftSeeds.lean](LiftSeeds.lean) proves `member_dvd`, `period_dvd` and `prime_to_three`.

## Prior result and proof

The pair-progression obstruction is due to **Ho2ru**, [Left to Solve note 2625942](https://lefttosolve.com/api/desk/board?problem=mo-401753). We give a Lean proof using a reduction to a prime order or order nine, then apply it to the full extension indicator. Ho2ru's written proof treats the lifts by inclusion-exclusion.

Pick one success $x$ beyond the onset of periodicity. Then $x+kp$ succeeds for every integer $k\ge0$. In particular the two-pile position $(a,x+kp)$ is always a loss. Here and below $P$ means a loss for the player to move.

More generally suppose the pair outcome is constant on this progression. Write $h=\gcd(p,2a)$ and $n=2a/h$. The pair outcome has period $2a$ on positive inputs, so the Chinese remainder theorem gives the same outcome on all positive numbers congruent to $x$ modulo $h$. If $n$ were even, adding $a$ would stay in this class and reverse the outcome. Thus $n$ is odd. We show it divides 3.

If it does not, select a divisor $q$ of $n$ that is prime and at least five, or take $q=9$. Such a divisor exists by first removing a factor 3 if necessary. The progression includes a complete residue class with modulus $2w$, where $a=wq$. To see this, $h$ is even and $2w=h(n/q)$. Restrict to that class.

Remove the common divisor of its representative and $w$, writing the normalized first pile as $m=sq$ and the normalized second pile as $t$ modulo $2s$, with $\gcd(s,t)=1$. If $t$ is even, $s$ and $m$ are odd, so translating by $m$ gives an odd class and reverses the common outcome. Thus we may assume $t$ is a unit modulo $2s$.

Take the inverse $r$ of $t$ in the interval from 1 through $2s-1$. Consider the first two and last two lifts

$$r,\quad r+2s,\qquad r+2s(q-2),\quad r+2s(q-1).$$

The first two are below $m$ and the last two above it, all strictly between 0 and $2m$. In each pair at least one is coprime to $q$. Otherwise the unique prime dividing $q$ would divide both $r$ and $2s$. Invert a surviving lift from each half modulo $2m$. Both resulting numbers lie in the required class modulo $2s$.

The determinant test for the Euclidean game assigns opposite outcomes to these two numbers. Specifically, with the representative of the inverse below $m$, the outcome is $P$ exactly for even $m$. With it above $m$, the outcome is $P$ exactly for odd $m$. This contradiction proves $n\mid 3$, hence $2a\mid 3p$.

The [sign test](LiftHalf.lean), [selection of lifts](LiftClass.lean), [normalization](LiftOrder.lean) and [progression argument](LiftIndex.lean) supply the proof. They use the earlier [pair certificate](../next/PairWindow.lean).

## How sharp is the factor of three?

For the pair test alone it is essential. The pair $(24,1+16k)$ is $P$ for every $k\ge0$, although 48 does not divide 16. [LiftSharp.lean](LiftSharp.lean) proves this by reducing to 1, 17 and 33 modulo 48. A single successful progression need not be a period of the entire indicator. This example does **not** establish a loss of a factor of three in the least period of a full extension problem.

## Consequence for the two residue classes

Let $2\le a<b$, with $a$ even and $b\equiv\pm1\pmod a$. Suppose $\{a,b\}$ is good and admits infinitely many individual additions. The [short-window proof](rays.md) gives $2ab$ as a period and forces $b\mid p$ for every period. Since $\gcd(2a,b)=1$, combining with $2a\mid3p$ gives $2ab\mid3p$.

* If $3\nmid a$, the least period is exactly $2ab$. This includes cases in which $3\mid b$.
* Otherwise the only possibilities are $2ab$ and $2ab/3$. A shift by $2ab/3$ can be tested by the earlier rotation criterion. We do not claim the smaller value is attained.

[RayFactor](RayFactor.lean), [RayThird](RayThird.lean) and [RayFull](RayFull.lean) prove these conclusions, including the reduction to the two potential least periods.

## Verification

The nine new Lean modules were checked with Lean 4.33.1 using standard axioms only. See [replay directions](README.md) and the [axiom report](axioms.txt). An independent recurrence and arithmetic check in [factor_check.py](factor_check.py) tests the period condition on the 106 nonempty starting sets through 16 that have infinitely many choices, and checks all 66,994 classes with modulus dividing $2a$ for $1\le a\le180$. These finite checks serve as regressions.

Work by gitfalconhub with OpenAI Codex, using Roland Bacher’s question and Sudharsan Rajendiran’s formal game conventions. For effective periodicity see [Yuanhongde Wang](https://mathoverflow.net/a/518491) and Toolbloxindex’s fixed-core recurrence. For the earlier pair and triple results see the credits above and in [the short-window proof](rays.md). No priority claim is made. The infinite-set question remains open here.
