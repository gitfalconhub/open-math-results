# One test for many rows of Bacher’s game

Here is a way to use a whole set of heap sizes in
[Roland Bacher’s game](https://mathoverflow.net/questions/401753).
A negative answer to the pair question would force simultaneous
restrictions on the number of changes in many rows. The restrictions
hold even when the two heap sizes have a common factor.

Take any finite list of integer functions $k_i(x)=A_i x+C_i$ with
$A_i,C_i>0$ and $x\ge0$. The list can include consecutive rows
$x+1,\ldots,x+s$. Split $x$ into classes modulo $d$.
The theorem below gives a single modulus $M$ such that for **every
positive multiple** $d$ of $M$, all but a prescribed fraction of
the classes pass a common test. In each passing class it applies to
**every** $x$ there, for **every** label $i$. There is no cutoff
on $x$. The list of exceptional classes can change with $d$.

The argument uses a finite count of subclasses to construct an
infinite sequence. It requires no assumptions about independence or
the distribution of primes. We include a separate numerical
consequence on prime powers and explain the role of the common factor.

## 1. Which answers are counted?

Let $P(m,y)$ denote a loss for the player to move on the **two** heaps
$m,y$. Let $F_k(r)$ denote a loss on
$$
 1,\quad 2,\quad 4k,\quad 4(2kT_k+r),\qquad
 T_k=1+\lceil k/3\rceil.
$$
For $k\ge5,r\ge1$ this is the ordinary periodic answer by
[QuickProbe](QuickProbe.lean). Write $V_k(a,n)$ for the number of
changes between neighboring answers from $a$ to $a+n$.
There are $n$ edges and no wraparound.

Write $\mathcal F$ for the existence of an infinite increasing
sequence of integers above 2 such that adjoining **any two** of them
to 1 and 2 gives a set whose fifteen nonempty subsets are losing.
Bacher asks about all nonempty finite subsets, including those
with more than two new heaps.

## 2. A simultaneous variation bound

Assume $\mathcal F$ fails. Fix positive integers $B,E$ and the list of
rows. There exists $M>0$ such that, for every $d>0$ divisible by $M$,
**fewer than $d/B$** of the classes $a\bmod d$ need to be discarded.
For any remaining class, take any $x\equiv a\bmod d$ and any label
with $k=A_i x+C_i\ge5$. Write
$$
 b=\gcd(k,A_i d),\qquad m=k/b,\qquad q=A_i d/b.
$$
In particular $b$ is constant within this class for this label.

* Mark every $1\le y<m$ with $P(m,y)=[y\text{ odd}]$.
  There is no coprimality condition. At all but fewer than $m/E$
  marked sites we have $F_k(by)=[y\text{ even}]$.
* In $[r,r+n]\subseteq[1,m-1]$, let $G_s$ count pairs of **successive**
  marks at odd distances $1,3,\ldots,2s-1$. For every such interval
  and every $s$,
  $$
     \boxed{G_s < V_k(br,bn)+2m/E.} \tag{1}
  $$
* If $q$ is odd, fewer than $m/E$ of **all** sites $1\le y<m$
  satisfy $P(m,y)=F_k(by)$. The number of adjacent changes in
  $P(m,\cdot)$ on the same interval is also strictly below
  $V_k(br,bn)+2m/E$.

These are the conclusions `simultaneous` in
[ClassSimultaneous](ClassSimultaneous.lean) and the definitions
`pressure` in [ClassGaps](ClassGaps.lean) and `more` in
[ClassSimultaneous](ClassSimultaneous.lean), all in namespace
`BCert.Cylinder`. The errors can concentrate. No small **relative**
error on an interval short compared with $m$ follows from (1) alone.

## 3. Why most classes must pass

First consider an arbitrary finite collection of relations $R_i(x,y)$.
We seek an infinite increasing sequence on which **one** $i$ gives
$R_i(x,y)$ for all earlier and later terms $x<y$.

A cell $C=(a,d)$ means the progression $a+dj$, $j\ge0$.
Its $h$ children are $(a+dj,dh)$, $0\le j<h$.
Call a cell exceptional if there is a single $x$ in it, a label
$i$ and a positive $h$ such that in at least a fraction $1/L$ of
its $h$ children we have $R_i(x,y)$ for all sufficiently large $y$
in that child. Here $L$ is a fixed positive integer. The thresholds
can depend on each choice.

We prove that in the absence of the desired sequence, for some $M$,
the fraction of exceptional classes modulo every multiple of $M$
is strictly less than $1/B$.

### The finite counting argument

Say a cell has an upper bound $t/N$ if, for some positive $f$, at
most a fraction $t/N$ of its $h$ children are exceptional whenever
$f\mid h$. All denominators here are positive. Bounds on each
of $d$ children average to a bound on their parent. To see this,
take a common multiple of the finitely many refinement requirements,
then count the two successive splits as one split.
See [ClassSplit](ClassSplit.lean), [ClassUpper](ClassUpper.lean)
and [ClassDiscount](ClassDiscount.lean).

Call a cell live if it lacks the upper bound $1/J$ for some
positive integer $J$. Given a live cell, we show how to take a
step with a live continuation.

1. First move to a live subcell whose elements all exceed any
   prescribed threshold $H$. Split into $2J(H+1)$ children.
   At most the first $H+1$ can meet $[0,H]$. If all the others were
   nonlive, use the trivial bound 1 on the first children and
   $1/(2J)$ on the rest. Averaging gives the forbidden bound $1/J$.
2. With $J$ a witness for this new cell, set $N=LJ^2$. Choose a
   descendant $C$ and a largest integer $t$ for which the upper
   bound $t/N$ fails at some descendant. The cell itself is allowed.
   Then $LJ\le t<N$, and every further descendant has upper bound
   $(t+1)/N$. There is a split into $d$ children of $C$ with at
   least $d/J$ exceptional children.
3. Suppose no exceptional child in this split has a witness whose
   successful children include a live cell. In each exceptional
   child choose one witness. Its successful children each admit
   $1/N$ and the rest admit $(t+1)/N$. Thus its own bound is at
   most $(t+1-J)/N$, since $t/L\ge J$. Averaging over the
   $d$ children saves at least another $J/J=1$ in the numerator.
   That gives $t/N$ for $C$, a contradiction.

This proves the step. See [ClassTail](ClassTail.lean),
[ClassPeak](ClassPeak.lean) and [ClassMass](ClassMass.lean).

If the initial cell $(0,1)$ is live, repeat the step, keeping the
new live child and raising the threshold past the witness and its
relation threshold. Every later center then works with this witness
in the label it chose. One label occurs infinitely often. Restricting
to that subsequence gives the desired relation for every pair.
Thus without such a sequence the initial cell admits the bound
$1/(B+1)$, proving the strict claim. See
[ClassSequence](ClassSequence.lean), [ClassClique](ClassClique.lean),
and `master` in [ClassMaster](ClassMaster.lean).

The use of a **single** witness per exceptional cell matters. It gives
a statement for every center in each passing class.

## 4. Returning to the game

Use $R_i(x,y)$ for goodness of the four-element set with added
heaps $4k_i(x),4k_i(y)$. An infinite sequence for one label gives
$\mathcal F$, since each label is strictly increasing. Apply the
previous argument with $L=2E$.

Fix a passing cell $(a,d)$, a center $x$ and a label. A **hit** at a
positive $z$ means $P(k,z)=F_k(z)=1$. In a subdivision into $h$
children, assume $2k\mid A_i d h$. Throughout child $j$ the future
indices $k_i(y)$ are congruent to $k_i(a+dj)$ modulo $2k$.
A hit at any positive representative of this class therefore makes
that child successful for $x$, by [UnitRows.test and carry](UnitRows.lean).
There must be fewer than $h/(2E)$ such children. See
[ClassGame](ClassGame.lean) and [ClassJoint](ClassJoint.lean).

Now $k_i(a)=bu$ for some $u$, since $x$ lies in the cell.
The child indices divided by $b$ are $u+qj$ modulo $2m$.
The two-heap test is unchanged by common scaling. Both predicates
$P(m,y)$ and $F_k(by)$ toggle when $y$ increases by $m$.
These facts are proved in the [earlier game results](progression.md).

**Even $q$.** Coprimality of $q,m$ makes $m$ odd, and $u$ is odd
since $m$ differs from $u$ by a multiple of $q$.
With $h=m$ the children visit each odd residue modulo $2m$ once.
At a wrong marked site $y$, either $y$ is odd and both predicates
are one, or $y$ is even and both are zero. In the second case
$y+m$ is an odd representative at which both are one.
Different such sites require different successful children.

**Odd $q$.** Take $h=2m$. Now the children visit **all** residues
modulo $2m$ once. Every agreement of the two predicates on $1\le y<m$
produces a hit at $by$ or $b(y+m)$. There are fewer than $m/E$
agreements. Every wrong marked site is an agreement.

This proves the error bounds, including the endpoints when $m=1$.
See [ClassCycle](ClassCycle.lean), [ClassError](ClassError.lean),
[ClassNormalize](ClassNormalize.lean), [ClassOpposite](ClassOpposite.lean)
and [ClassBoth](ClassBoth.lean).

For (1), change each wrong marked bit in the sampled word to its
prescribed value. Every consecutive pair of marks an odd distance
apart now needs a change. Their edge intervals are disjoint by
[OddGaps](OddGaps.lean). Each corrected site costs at most two
changes. Each change in the original sample requires a physical
change within its own stretch of $b$ edges. This proves (1).
The same argument applied to the complement of the pair word gives
the last assertion for odd $q$. See [ClassRepair](ClassRepair.lean).

## 5. A rate on selected rows in each passing class

Fix positive integers $H,T,B$. Choose the accuracy in Section 2 as
$$
 E=2(3H+1)(6H+1)T.
$$
The common modulus and classes can be chosen so that in **every**
passing class, for **each** label, there is $D>0$ and arbitrarily
large primes $p$ for which the following holds. For every $t\ge1$
there is a center $x$ in that class with
$$
 m=p^{3Dt+1},\qquad k=k_i(x)=bm,\qquad
 b=\gcd(k_i(a),A_i d).
$$
Every $1\le r\le r+n<m$ with $Tn\ge m$ then satisfies
$$
 \boxed{Hn\le (3H+1)V_k(br,bn).} \tag{2}
$$
The rate is per **sampled** edge. Per physical edge it is
$H/((3H+1)b)$. With $H=3$ the lower bound is $30\%$ if $b=1$
and $15\%$ if $b=2$. The factor $b$ can be larger.
The large primes and exponent step may depend on the label and
the class. Only the selected sequences within each passing class are asserted
to satisfy (2).

**Proof.** Use the same $u,q$ as above. Since $\gcd(u,q)=1$,
take arbitrarily large primes $p\equiv u\bmod q$. Euler’s theorem
with $D=\varphi(q)$ gives $m=u+qz$ for some $z\ge0$, so choose
$x=a+dz$. This keeps the common divisor equal to $b$.

Put $j=Dt$. For large $p$, the length assumption gives $p^{j+2}\le n$
because $j+3\le3j+1$ and $p>T$. Every canonical even-inverse site
is marked by [TwinMarks](TwinMarks.lean). The [earlier one-third
estimate](ThirdLower.lean) applied to the corrected word with
parameter $2H$ gives
$$
  2Hn\le (6H+1)(V_k(br,bn)+2e),
$$
where $e$ counts all wrong marked bits. Now $Ee<m\le Tn$,
so $2(3H+1)(6H+1)e<n$. Multiplying the last displayed inequality
by $3H+1$ gives (2). See [ClassNumber](ClassNumber.lean),
[ClassRate](ClassRate.lean), [ClassPrimes](ClassPrimes.lean)
and `almost_all` in [ClassConclusion](ClassConclusion.lean).

## 6. A way to test an upper bound

[ClassCriterion](ClassCriterion.lean) connects the result to the
[earlier-window estimate](interval-traces.md). Fix the labels, $E$
and $B$. Suppose for every proposed modulus $M$ there is a positive
multiple $d$ on which at least $d/B$ classes each have one center
and label with an eligible interval and
$$
    E\,G_s\ \ge\ E\,U_k(br,bn)+2m,
$$
where $U_k$ is the upper side of (2) in that earlier note at any
allowed cut. Then $\mathcal F$ holds. Indeed (1) rules out each
such class. Establishing this supply of witnesses remains open.

## 7. Verification and credit

The [axiom report](classes-axioms.txt) covers 49 named theorems.
See the [replay instructions](README.md#verification-and-replay).
The new game assertions use the original losing-position definition
and the standard axioms of Lean.

The separate [finite checker](check_classes.py) uses the legal move
lists for $5\le k\le31$. It checks both period parities and counts
the cost of repairing marks on 5,812 intervals. Its 392 marked sites
with multiplicity include 127 nonunits. It runs with
`python3 check_classes.py` and makes no assumption about the
existence of an infinite family.

Work by gitfalconhub with Codex. The problem is due to Roland Bacher.
See the [base formalization credit to Sudharsan Rajendiran](../lean/BacherDefs.lean)
and the [paired-row credits](paired-rows.md) including Ho2ru and
UlteriorAI. The argument uses the existing [pair test](UnitRows.lean),
[marked positions](PartnerMarks.lean), [odd-gap count](third.md)
and [interval estimates](interval-traces.md). We make no priority
claim. The pair question and Bacher’s full question remain open here.
