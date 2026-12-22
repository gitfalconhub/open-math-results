# What an infinite family of scaled copies would require

Let $S$ be a good set in [Bacher’s game](https://mathoverflow.net/questions/401753). Every nonempty finite subset must lose for the player about to move. A copy of a pattern $A$ at scale $u$ means $u>0$ and $uA\subseteq S$. We count **different positive scales**. This question differs from how many individual numbers can be added to $A$.

The following restriction applies when every good set containing $A$ has only finitely many copies of $A$. Call this the **hypothesis on copies**. It holds, for example, if the pattern has only finitely many possible individual additions. It can hold even with infinitely many choices of a single new number.

## The restriction

Suppose $A$ contains $k$ and $kr$ with $k>0$ and $r$ one of $2,4,6,12$. Assume the hypothesis on copies.

**If some good set contains infinitely many copies of $A$, one prime $p$ must work simultaneously at every bound in the test below.** At ratios 2 and 4 the prime has to be 2. At ratios 6 and 12 the options are 2 and 3.

For every $B$ there must be an integer $d>B$ with no prime factor at most $B$, and an infinite good set $T$, such that

* $dA\subseteq T$,
* for every $n,m$ there exists $v>m$ with $p^n\mid v$, $\gcd(d,v)=1$ and $vA\subseteq T$.

Here $T$ can change with $d$, but at fixed $d$ it works for all $n,m$. The proof actually supplies a sequence of pairwise coprime $d$'s with arbitrarily rapid separation of their prime factors. See [sequence and rough_scales](CopyRough.lean).

Even without the ratio assumption, [fresh](CopyEscape.lean) supplies the conclusion for a pattern with any positive member if one omits $p^n\mid v$.

### Three examples

| Pattern $A$ | Reason for the hypothesis on copies | Necessary prime |
| --- | --- | --- |
| $\{1,2,72\}$ | In a good superset, 36 and 72 are the only possible positive multiples of nine. Thus a copy at scale $u$ forces $72u=72$. | 2 |
| $\{3,12,16\}$ | The only individual additions are 64 and 96. | 2 |
| $\{3,4,24\}$ | There are exactly 70 individual additions. | 2 or 3 |

The [three applications](CopyApplications.lean) use the earlier proofs for [72](first-block.md), [16](sixteen.md) and [24](seventy.md). The first pattern has infinitely many individual additions. This illustrates why counting only copies in the hypothesis is useful.

## A finite test at each d

Fix a finite positive pattern $A$ and a positive scale $d$. For a proposed second scale $v$ test the following condition $F(v)$.

1. $\gcd(d,v)=1$.
2. For **each** $t\in A$ the set $dA\cup\{tv\}$ is good.

A single $v$ must pass all these tests. Different members of $vA$ are added separately. This is weaker than requiring $dA\cup vA$ to be good. At fixed $d$, the condition is eventually periodic. Use any verified period $P$ of the one-number test on $dA$ divisible by $d$, valid from $a$ on. The [uniform dilation theorem](dilations.md) supplies one such choice. The constants can be large. Since $t\ge1$, increasing $v$ by $P$ repeatedly shifts each $tv$ by $P$, and the coprimality test is unchanged.

Write $P=p^e R$ with $p\nmid R$. Then

$$
  \big(\forall n,m\ \exists v>m,\quad p^n\mid v,\ F(v)\big)
  \iff
  \big(\exists y\in[a,a+P),\quad p^e\mid y,\ F(y)\big).
$$

For necessity, reduce a large successful multiple of $p^e$ into the window. For sufficiency, write $y=p^e t$. The Chinese remainder theorem gives arbitrarily large $q$ that are $0$ modulo $p^n$ and $t$ modulo $R$. Then $p^e q$ has the required factors and is congruent to $y$ modulo $P$.

This equivalence concerns exactly the separate tests. It gives a **necessary condition** for infinite repetition of a pattern satisfying the hypotheses. To rule out such repetition, it suffices to show that for each permitted prime some bound $B$ excludes all eligible $d$ in the finite test. There remain infinitely many $d$ to consider in general. See [the periodic lemma](CopyWindow.lean) and [the game theorem](CopyTest.lean).

## Why there must be a recurring prime

Take the set of scales $u$ of all copies in $S$. It is good. Multiplication by $k$ embeds it into $S$, and the moves respect common scaling. Apply [the gcd subsequence theorem](gcd-patterns.md) to the scales. Write the selected increasing scales $x_i=g_i h_i$, where $g_i\mid g_j$ and $\gcd(x_i,x_j)=g_i$ for $i<j$. In particular $h_i$ is coprime to $x_j/g_i$ and to every later $h_j$.

For each $i$ the set $T_i=\{z:g_i z\in S\}$ is good. It contains $h_i A$ together with all the later copies at scales $x_j/g_i$. If $h_i=1$ this contradicts the hypothesis on copies. Thus the $h_i$ are greater than one. Their coprimality excludes all small prime factors eventually.

Fix $i$. If $g_j/g_i$ were coprime to $2r$ infinitely often, so would $x_j/g_i$ be, since $h_j$ eventually has no prime factors of $2r$. These unbounded numbers $u=x_j/g_i$ give both $kg_i u$ and $kg_i r u$ in $S$. The [ratio bound](RatioBound.lean) makes this impossible. At a fixed scale, two different starts coprime to $2r$ cannot have the same residue modulo $2r$. This step uses only pair tests. See [CopyFactors](CopyFactors.lean).

Consequently each $g_i$ eventually acquires another factor 2 or, when $3\mid r$, possibly 3. If every index has a later index with $2g_i\mid g_j$, iterate to obtain arbitrarily high powers of 2. Otherwise, after the first failure, no further quotient can be even. All subsequent growth required by the ratio bound must then use 3. The divisibility chain makes the gained powers permanent. This proves the claim about one prime for the whole sequence. [CopyPower](CopyPower.lean) and [CopyTower](CopyTower.lean) formalize these steps.

## Verification and attribution

Lean 4.33.1 checks the general theorems with only the standard axioms. No new native calculations enter these eight files. The three numerical applications reuse earlier finite certificates, whose native dependencies appear in the [audit](axioms.txt). See the [replay instructions](README.md).

This AI-assisted work by gitfalconhub uses Roland Bacher’s question and the game conventions formalized by Sudharsan Rajendiran. The period argument builds on [Yuanhongde Wang](https://mathoverflow.net/a/518491) and Toolbloxindex. For related [Left to Solve notes](https://lefttosolve.com/api/desk/board?problem=mo-401753), see Ho2ru on residue limits and the obstruction at 72, and yuka30240 on limits and pair constructions. No priority claim is made. Bacher’s general infinite-set question remains open here.
