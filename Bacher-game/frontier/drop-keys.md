# Distinct preceding-row positions for new drops in Bacher’s game

A change from 1 to 0 will be called a **drop**. We give two bounds for
the number of changes between adjacent answers. The first counts a
site just once over a whole time interval. The second counts only rises
of two projections and a correction at the left endpoint. Both apply
to the ordinary game, with no assumptions on how the rows behave.

We also exclude both alternating words of length six at a specific
intermediate observation on an infinite arithmetic progression. If the
final word alternates as required by the [two-end argument](twin-ends.md),
then **three distinct losing positions** must occur in the preceding
row, in locations specified below. Whether the final words satisfy
the needed asymptotic bound is open.

## The two estimates

Use the [paired rows](paired-rows.md) of [Roland Bacher’s game](https://mathoverflow.net/questions/401753).
Let $P(a,b)$ indicate a loss for the player to move with heaps $1,2,a,b$.
Write

$$
 E_i(x)=P(2i,2x),\quad H_i(x)=P(2i,2x+1),\quad
 D_i(x)=P(2i+1,2x+1),\quad Z_i=H_i\lor D_i .
$$

Put $k\ge5$, $i=2k$, $m=i-1$ and $W_j(r)=E_i(2ji+2r)$ for
$1\le r<k$. The [earlier period](earlier-rows.md) gives the final
word $F_k=W_T$ with $T=1+\lceil k/3\rceil$. Denote the number of
changes on $[a,a+n]$ in $W_j$ by $V_j$, where $a\ge1$ and $a+n<k$.
Let $D^*_j$ be the **set** of drop starts in $[a,a+n)$.
Take any $1\le t\le u$. For $t\le j<u$ set

$$
 y_v=(2j+1)i+2v,\quad x_v=y_v+i,\quad B_v=E_m(x_v),\quad
 \sigma_v=Z_m(y_v-1).
$$

A rise at $v$ means 0 at $v$ and 1 at $v+1$.

### Counting sites once

Form a set $K$ of sites $a-1\le v<a+n$. Include $v$ if some step
$j$ satisfies at least one of the following conditions.

* $E_m(y_v)=1$.
* $B$ rises at $v$.
* $\sigma_{v+1}=1$ and either $\sigma_v=0$ or $Z_m(y_v)=1$.

Then

$$
 |D^*_u\setminus D^*_t|\le |K|,\qquad
 \boxed{V_u\le 2|D^*_t|+2|K|+1.}
$$

For the sharper signed version, add $W_u(a)+2|D^*_t\setminus D^*_u|$
to the left side of the boxed inequality and replace the final 1 on
the right by $W_u(a+n)$. This follows from
$V_j+W_j(a)=2|D^*_j|+W_j(a+n)$.

**Reason for the two-site test.** Choose a drop at $r$ in the final
observation of the interval, absent at its start. Work at the last
step $j$ where it is absent. If either $B$ or $\sigma$ rises at $r$,
use site $r$. Otherwise [the local rule](DropPair.lean) gives
$E_i(y_{r+1})=1$, $\sigma_r=1$ and $W_j(r+1)=0$. In detail,
$W_{j+1}(r)=1$ excludes $B_r$ and the next ordinary column.
The closed gate at the next drop site and $B_{r+1}=0$ force the
middle one. If $\sigma_r=0$, the absence of a rise would give three
consecutive zeros of $Z_m$ about $y_r$, contrary to [the odd-odd
recurrence](Precursor.lean).

If $E_m(y_r)=1$ use site $r$. Otherwise, unless $r-1$ passes the third
test, $Z_m$ on $y_r-3,y_r-2,y_r-1$ reads 101. The open gate two
columns to the west excludes $E_i(y_r-1)$, and the recurrence forces
$W_j(r)=1$. This would already be a drop, a contradiction. Thus $r-1$
or $r$ belongs to $K$. Distinct final drops are separated by at least
two sites, so these choices are disjoint. See
[DropKeys](DropKeys.lean) and [DropProjected](DropProjected.lean).

**Physical meaning.** Each positive test can be assigned a losing
position in row $m$ whose paired column is even. The first two tests
use the last heap $2y_v$ or $2(x_v+2)$. In the third, take $z=y_v$
if $Z_m(y_v)=1$. Otherwise $Z_m(y_v-1)=0$ and the three-zero
exclusion gives $Z_m(y_v-2)=1$, so take $z=y_v-2$. Use last heap
$2z+1$ and third heap $2m$ or $2m+1$ according to which bit is true.
The original column is recovered from

$$
 y_v=z+2[Z_m(z+1)=0].
$$

Consequently even the choices for adjacent sites cannot share this
last heap. For a fixed $j$ the two ordinary ranges are disjoint.
All assigned heaps lie in
$[2i(2j+1)-3,\,2i(2j+3)-3)$, disjoint as $j$ varies. These are the
[existence and uniqueness lemmas](DropPhysical.lean).

### Counting only rises and a boundary term

Let $R$ count all rises of $B$ and of $\sigma$ on the $n$ edges,
summed over $t\le j<u$. Count a simultaneous rise twice. Put
$J=\sum_{j=t}^{u-1}[E_m(x_a-1)=0]$. Then

$$
 \boxed{V_u\le V_t+2(R+J+1).}
$$

Write $A=W_j$, $C=W_{j+1}$, $d_r(A)=[A_r=1,A_{r+1}=0]$, and
introduce a temporary bit

$$
 h_r=[A_r=0]\,\sigma_r\,[C_r\lor B_r\lor B_{r-1}].
$$

The [local inequality](DropNet.lean) is

$$
 d_r(C)+h_{r+1}\le d_r(A)+h_r+[B\text{ rises at }r]+
 [\sigma\text{ rises at }r].
$$

It uses the middle-one argument above and the
[three-one case](GapTriple.lean) at the end of a zero run. The latter
applies at every step since $m$ is odd and $y_r$ is even. In particular,
an odd quotient of division by $m$ cannot start at $y_r$.
The western column also gives
$h_a+A_a\le C_a+[E_m(x_a-1)=0]$.
Sum first over the edges, then over time. Keeping the right-hand
endpoint credit, [DropTally](DropTally.lean) gives

$$
 V_u+W_t(a)+W_t(a+n)+2\sum_j h_{a+n}
 \le V_t+W_u(a)+W_u(a+n)+2(R+J).
$$

For $u=T$ take the smaller of the two boxed bounds.
[DropCriterion](DropCriterion.lean) proves the result directly for the
ordinary four heaps. In particular the [one-third argument](third.md)
applies with this minimum substituted for the actual variation in its
sufficient condition. The earlier word and the preceding physical row
suffice to calculate both upper bounds.

## A six-site exclusion in the second observation

For every $k$ with $465585120\mid k+1$, the word $W_2(8),\dots,W_2(13)$
is neither 101010 nor 010101. Thus on these five edges
**$V_2\le4$**. See [SecondPattern](SecondPattern.lean) and
[SecondChanges](SecondChanges.lean).

The modulus is $2\operatorname{lcm}(1,\dots,21)$. Let $N=2(k+1)$.
The local computation uses $E,H,D$ in row $N-a$ at column $qN+z-40$
for $1\le q\le4$. The six targets have $a=2$, $q=4$ and $z=32+2r$.
The [quotient and lag identities](SecondGeometry.lean) and
[diagonal rules](SecondCorners.lean) give the hypotheses of
[the strip calculation](SecondStrip.lean) for every game satisfying
the ordinary losing-position definition. First-band lags may cross
the diagonal. The small rows used there have index at most 42.
For even $h\le42$, $2h$ divides $N$, so the [verified input
table](SecondTable.lean) supplies the representative at
$744-((744+a)\bmod 2h)$ via the [period theorem](SecondInputs.lean).
Odd rows use their settled parity. Unspecified inputs are free.

| Excluded word | Atoms | Input clauses used | Derived clauses |
|---|---:|---:|---:|
| [101010](SecondWitness.lean) | 3,938 | 4,735 | 2,985 |
| [010101](SecondReverse.lean) | 4,354 | 5,489 | 3,345 |

CaDiCaL found the contradictions. [SecondReplay](SecondReplay.lean)
builds Lean proof terms from the rules, the six assumed bits, and
lists of earlier clauses for unit propagation. All data are inside
the Lean files. Checking either conclusion requires no solver.

### What must happen later

If the five edges attain full variation at a later time,
[DropChanges](DropChanges.lean) selects the **last** observation with
variation at most four. The next update has one of the signals in
[DropJump](DropJump.lean) or [DropInverse](DropInverse.lean), according to
which orientation is created. The variation stays five from that point
through the chosen later time, even if the orientation changes.

Suppose now that $F_k(r)=[r\text{ even}]$ for $2\le r\le13$.
The [earlier result](two-creations.md) forbids 101 on sites 2–4 and
10 on sites 6–7 at time one. The new result forbids 101010 on
8–13 at time two. Each interval therefore contains a site which
[changes and stays changed](SecondSwitch.lean) through $T$.

More specifically, the first interval forces at least one missing
drop among starts 2 and 4, using site 5 as well in the final word.
Start 6 gives another missing drop. The third interval forces a
missing drop among starts 8, 10 and 12. The corresponding tests of the
preceding row occur in **disjoint** ranges.

| Index $v$ | Required update $j$ |
|---|---|
| 1 through 4 | $1\le j<T$ |
| 5 or 6 | $1\le j<T$ |
| 7 through 12 | $2\le j<T$ |

Each range must contain at least one positive test defining $K$.
By the physical assignment the three losing positions have different
last heaps. If alternation also includes site 14,
[SecondCourse](SecondCourse.lean) gives a late odd-odd witness for a
new 101 centered at 9, 11 or 13. The latter witness need not be
distinct from every earlier odd-odd witness.

Write $\mathcal F$ for the existence of infinitely many distinct
additions to $\{1,2\}$ such that every two additions form a good
four-set with 1 and 2. All 15 nonempty subsets of each such set must
lose for the player to move. If $\mathcal F$ fails, the
[two-end theorem](twin-ends.md) at width 19 supplies, beyond any bound,
a progression of $k$ satisfying the modulus and final alternation.
It contains arbitrarily large primes. [DropThree](DropThree.lean)
therefore gives this necessary three-range condition on a whole
progression. Excluding it for all sufficiently large primes satisfying
the modulus would prove $\mathcal F$. The original problem would still
ask about subsets containing more than two additions.

## Independent check and scope

[The direct checker](key_check.cpp) evaluates the legal moves on
three types of heap multisets. For $5\le k\le416$, it checks 29,046
updates and 7,998,751 adjacent edge comparisons. All 156,316 new
drops have the stated two-site cover. There are 1,443,063 positive site-time tests over these rows.
No two tests for the same $k$ use the same last heap. The program also checks the directed local inequality, both
endpoint inequalities on the tested edges and the two upper bounds.

```sh
c++ -std=c++17 -O3 key_check.cpp -o key_check
./key_check 416
```

On the entire interval $[1,k-1]$ with $u=T$ and
$t=\max(1,\lfloor k/7\rfloor)$, the last tested $k$ where the first
upper bound reaches 30% of $k-2$ is 316. For the second bound it is
48. At $t=\max(1,\lfloor k/8\rfloor)$ both still reach that threshold
at 416. These observations concern the estimates. They prove no
threshold for all larger $k$. The finite sample is also far below the
first $k$ in the six-site theorem.

See the [77 theorem audits](drop-keys-axioms.txt) and [replay
instructions](README.md#verification-and-replay). Work by gitfalconhub
with Codex and independent agent checks. The proof builds on
[the earlier paired-row work and credits](earlier-rows.md), including
Ho2ru and UlteriorAI, the problem formalization by Sudharsan
Rajendiran, and the [directed change identities](directed-changes.md).
The search used [CaDiCaL](https://github.com/arminbiere/cadical)
and [PySAT](https://github.com/pysathq/pysat). No priority claim is made.
