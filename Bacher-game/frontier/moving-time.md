# Reading an entire interval earlier

In [Bacher’s game](https://mathoverflow.net/questions/401753), write
$P(a,b)$ for a loss on $1,2,a,b$. Given $k$, put $i=2k$,
$q=\lfloor k/3\rfloor$ and

$$
 W_j(r)=P(4k,4(2kj+r)),\qquad F(r)=W_{q+1}(r),\qquad 1\le r<k .
$$

The [period bound](earlier-phase.md) identifies $F$ with all later
readings. The number of changes $V(A;a,n)$ counts the unequal
neighbors in $A(a),\ldots,A(a+n)$.

## A fixed time with no loss in the count

For $k=3q$ or $3q+1$ and $q\ge12$ we have

$$
 \boxed{F(r)=W_{q-1}(r)\qquad(k-2q+4\le r\le k-q-7).}
$$

Thus **every subinterval** there has exactly the same change count
at time $q-1$ as at the end. This also covers the sites inside
constant stretches. For $k=3q+1$, the [earlier comparison](suffix-copy.md)
controls changes over a larger range with a possible endpoint loss.

## Moving the time

The time can be chosen from an older row. Write
$E_g(x)=P(2g,2x)$, $H_g(x)=P(2g,2x+1)$ and
$D_g(x)=P(2g+1,2x+1)$. For even $g$, call a column $x$ regular when
these three answers are zero for odd $x$, and for even $x$ obey

$$
 E_g(x)=1-E_g(x-g),\quad
 H_g(x)=[\lfloor x/g\rfloor\ \text{odd}]\,(1-E_g(x)),\quad
 D_g(x)=1-H_g(x).
$$

Take $12\le j\le q$, $k-2j+4\le r\le k-j-7$ and let

$$
 W=2ji+2r,\qquad X=W-i,\qquad Y=W-2i,\qquad g=i-4 .
$$

**Local rule.** If row $g$ is regular on the 31 columns
$[W-6,W+4]$, $[X-6,X+4]$, $[Y-4,Y+4]$, then

$$
 W_j(r)=W_{j-1}(r),\qquad
 E_{i-1}(W-2)=1\ \Longrightarrow\ E_{i-1}(Y)=1 .
$$

The latter moves a one back by exactly $2(i-1)$ columns. No assumption
is made about the row outside the three windows.

**Interval rule.** For $12\le j\le q$ and $k-2j+4\le a\le a+n\le k-j-9$,
if row $g$ is regular at every $x\ge 2(j-1)i+2a-4$, then

$$
 F(r)=W_{j-1}(r)\quad(a\le r\le a+n),\qquad
 V(F;a,n)=V(W_{j-1};a,n).
$$

This permits times much earlier than $q$ when the older row has
already settled. The amount gained is conditional on that older row.

## Why it works

At a column $x=(2j+1-t)i+2r+z-24$ in the three windows, the quotient
upon division by $i-d$ is $2j+1-t+[d\ge2]$ for $0\le d\le4$.
Indeed, subtract $(i-d)(2j+1-t)$ from $x$. The result
$2r+z-24+d(2j+1-t)$ lies in $[0,i-d)$ for $d=0,1$ and in
$[i-d,2(i-d))$ for $2\le d\le4$. Here $1\le t\le3$ and
$18\le z\le28$. The lag $x-(i-d)$ has coordinates $(t+1,z+d)$.
See [CrossingSite](CrossingSite.lean).

These quotients fix the mixed gates in the [paired-row laws](paired-rows.md).
[CrossingView](CrossingView.lean) supplies their clauses and the regular
bits. [CrossingCore](CrossingCore.lean) proves the two local conclusions
by contradiction, with 154 inputs and 53 derived clauses for equality
and 93 inputs and 37 derived clauses for the implication. CaDiCaL
supplied propagation hints. [FlowReplay](FlowReplay.lean) reconstructs
the logical derivations inside Lean. [CrossingAt](CrossingAt.lean)
specializes the conclusions to the actual game.

For the fixed time, the known phase threshold in row $g$ for the
two stated residues is $(i-5)2q+1$. At the first site, $Y-4$ exceeds
that threshold by $6q-2k+3\ge1$. Use the local rule at $j=q$
and the [agreement of $W_q$ with $F$](suffix-transfer.md).

For the interval rule, the older tail makes the windows available
at $j,j+1,j+2$ up to $q$. This explains the margin of nine.
The same tail begins by $(i-3)(2j+1)$. The ordinary odd-row reset
and even-row propagation first give regularity in row $i-2$ from
$(i-3)(2j+2)+1$, then in row $i$ from $(i-1)(2j+4)+1$.
Two successive toggles now give $W_{t+1}(r)=W_t(r)$ for $t\ge j+2$.
Continue to $q$ and use the same suffix agreement.
[CrossingBoot](CrossingBoot.lean), [CrossingFreeze](CrossingFreeze.lean)
and [CrossingRates](CrossingRates.lean) prove these steps.

## Implication for the infinite family

Let $\mathcal F$ mean an infinite increasing sequence above 2 such
that every two of its terms, together with 1 and 2, form a set with
all 15 nonempty subsets losing. The original problem asks about
arbitrary finite subsets.

If $\mathcal F$ fails, take any reduced residue class with odd modulus,
restricted to odd indices above a bound. It has a finer such class
where, for every integer $D>0$, there exists an integer $m>0$ with
the following property. For each integer $M>0$ and all sufficiently
large primes $p$ in this finer class, every $k=p^{mt+1}$ with integer
$t>0$ satisfies

$$
 (3M+1)V(W_{j-1};a,n)>Mn
$$

for **all** the choices in the interval rule with $n^D\ge k$.
Apply the [one-third estimate](third.md) with parameter $2M$,
transfer the count, and use $n>0$. [CrossingPower](CrossingPower.lean)
also gives the precise contrapositive. Finding one qualifying slow
interval for each of the necessary choices of parameters would suffice.
We have no proof yet of such an unbounded supply.

## Verification

The 19 endpoints in these eight files replay with at most `propext`,
`Classical.choice` and `Quot.sound`. See the [axiom report](crossing-axioms.txt)
and [replay instructions](README.md#verification-and-replay).
[check_crossing.py](check_crossing.py) separately rebuilds the
clauses and checks every propagation. [check_crossing.cpp](check_crossing.cpp)
evaluates the original legal moves from the small triangle.

```sh
python3 check_crossing.py
c++ -O3 -std=c++17 check_crossing.cpp -o check_crossing
./check_crossing 960 > crossing.txt
python3 check_crossing.py crossing.txt
```

For $36\le k\le960$, all 14,942,622 eligible triples $(k,j,r)$
were checked. The local rule applied 12,894,965 times, including 417
positive antecedents for the backward implication. Outside its
hypotheses the two successive readings differed 388,641 times.
The interval rule certified 12,599,488 sites, all agreeing with $F$.

For each $(k,j)$ use the largest interval in the interval rule,
taking the first site allowed by the last irregular column of row
$g$. Among the 89,380 resulting intervals with $n^2\ge k$, 87,637
had at most one change per five edges on average. Of 897 rows
with such intervals, only $68,89,121$ lacked one meeting this rate.
For example, at $k=960$, taking $j=130$ gives 13 changes in 117
edges at time 129, compared with the standard final time 321.
These counts are finite evidence only.

Work by gitfalconhub with Codex. The [game definitions](../lean/BacherDefs.lean)
credit Sudharsan Rajendiran. See the [paired-row credits](paired-rows.md)
for Ho2ru and UlteriorAI, and the [arithmetic argument](third.md)
for earlier results. We make no priority claim.
