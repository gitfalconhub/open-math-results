# A nine-bit test before Bacher’s answers stabilize

Let $P(a,x)$ be the losing predicate of $(1,2,a,x)$ in Roland
Bacher’s [game](https://mathoverflow.net/questions/401753). Write

$$
 W_t^k(r)=P(4k,4(2kt+r)),\quad q=\lfloor k/3\rfloor,\quad
 v=W_q^k,\quad F_k=W_{q+1}^k,\qquad 1\le r<k.
$$

By [FastProject](FastProject.lean), $F_k$ is the final reading.
A change is between two adjacent sites in ordinary order, with no wraparound.

As before, $\mathcal F$ asks for a strictly increasing infinite sequence
of numbers greater than 2 such that any **two** of them adjoined to
1 and 2 make all 15 nonempty subsets losing. The full problem asks
for the property on all finite nonempty subsets.

## Three possible words

If $\mathcal F$ fails, there must be arbitrarily large primes
$p\equiv11\bmod 12$ at which **sites 21 through 29 of the earlier
reading** $W_{\lfloor p/3\rfloor}^p$ give one of these words.

```text
000101010
010100010
010101010
```

In fact there is a fixed $d>0$ such that for arbitrarily large such
$p$, every $k=p^{dj+1}$, $j\ge0$, satisfies this test. The choice
among the three strings may vary. Excluding them all for sufficiently
large primes in the stated class would prove $\mathcal F$.

There is also a version at every length. For each fixed positive
integer $m$, failure forces a reduced arithmetic progression of $k$
above a cutoff such that

$$
 \boxed{V(v;21,8m)\ge6m.}
$$

This counts the $8m$ edges from site 21 to $21+8m$.
The progression may depend on $m$. It also gives arbitrarily large
prime bases and an exponent step as above. The estimate applies
to a prescribed initial stretch. See [the quarter test](quarter-test.md)
for a separate bound on the whole word.

## Forcing two neighboring rows

Put $k=2n+1$ with $n$ odd. Use the two primitive labels
$k$ at scale 1 and $n$ at scale 2. The second physical row is $k-1$.
Call a residue marked modulo an odd label if its inverse exists
and is even in the usual interval of representatives.

Maintain $n$ in a progression modulo an even $M$ with both labels
coprime to $M$. A hit at primitive label $p$ and scale $d$ uses a
positive odd representative $y$ at which the pair $(p,y)$ and the
late four-heap test at scale $d$ are both losing. Impose one of the
following additional protections.

| Primitive label | Required units modulo that label | New condition on future $n'$ |
|---|---|---|
| $k=2n+1$ | $y,y-1$ | $n'\equiv(y-1)/2\bmod k$ |
| $n$ | $y,2y+1$ | $n'\equiv y\bmod n$ |

CRT preserves both units. Odd parity makes the new test congruence
valid modulo twice the label. Increasing the cutoff allows
[UnitRows.test and carry](UnitRows.lean) to certify all 15 subsets
against every later selection. If a protected hit were possible in
every refinement on one fixed side, iteration would give $\mathcal F$.
Under failure, refine first to exclude all protected hits on one side
and then on the other. This extends [the two-end argument](twin-ends.md)
to distinct scales. See [FlowCourse](FlowCourse.lean) and
[FlowBoth](FlowBoth.lean).

At a protected mark, the determinant criterion and the toggle
by the primitive label now force the value at the site. Use the odd
representative of $r$ or $t$, adding the label if necessary. In
[FlowMarks](FlowMarks.lean) and [FlowRead](FlowRead.lean) this gives

$$
 \begin{aligned}
 F_k(r)&=[r\ \mathrm{even}] &&\text{if marked and }(r-1,k)=1,\\
 F_{2n}(2t)&=[t\ \mathrm{even}] &&\text{if marked and }(2t+1,n)=1.
 \end{aligned}
$$

## Choosing a fixed width

For $N=21+8m$ start with $n>3N+100$ and
$n\equiv-1\bmod 2(3N+6)!$. These conditions survive the refinements.
We have $n\equiv5\bmod6$, $k\equiv11\bmod12$ and $q=(2n-1)/3$
odd. On $2\le r\le N$ the inverse $(k+1)/r$ marks the lower row.

The upper bit used by the last update is $U_r=F_{k-1}(2q+r)$.
At each even $6\le r\le N$ put $t=q+r/2$ and $c=3r/2-1$.
Then $3t=2n+c$. The integer $3(n+1)/c$ is an even inverse of
$t$ modulo $n$ strictly below $n$, since $c\ge8$. The extra unit
test follows by using $3(2t+1)=4n+2c+3$ and $2c+3\mid n+1$.
This proves the two prescriptions

$$
 F_k(r)=[r\ \mathrm{even}],\qquad U_r=[r\equiv2\bmod4]
 \quad\text{on the respective sites.}
$$

[FlowAlign](FlowAlign.lean) checks the inverses and endpoints.
The reduced class for $k$ is obtained by doubling the modulus
for $n$ and adding one to twice its representative. Dirichlet’s
theorem supplies arbitrarily large primes. Taking the totient of
that doubled modulus as exponent step keeps all the indicated powers
in the same class.

## The two-fill exclusion

From site 6 through $N$ we have $F_k=v\lor B$, where $B$ is the actual final fill
and $B_r=1$ requires $U_r=1$. The [small side term](FastGuard.lean)
is absent. Thus odd sites have $v=0$, and multiples of four have
$v=1$. The remaining question concerns sites $s\equiv2\bmod4$.

Here is the additional local rule from
[FlowSeparate](FlowSeparate.lean). Take $k\ge12$, $3\nmid k$,
$s\ge22$, $s+14\le k-2(q+1)$. If

$$
 U_{s-4}=1,\qquad
 (F_k(s-3),F_k(s-2),F_k(s-1),F_k(s+1))=(0,1,0,0),
$$

then $B_s$ and $B_{s+4}$ cannot both be one.
The rule is a finite implication of paired recurrences and
phase inequalities. [FlowApart](FlowApart.lean) contains a
certificate found with CaDiCaL. [FlowReplay](FlowReplay.lean)
turns its 959 deductions into an ordinary proof term. The translation
to these physical columns and the range checks use
[PackGame](PackGame.lean) and [PackRules](PackRules.lean).

Apply the rule at $s=22+8i$ for $0\le i<m$. Both final bits are
one, so either $v_s$ or $v_{s+4}$ is one. Together with $v_{s+2}$
and $v_{s+6}$ this gives at least three isolated earlier ones per
block. Each contributes two changes, and successive blocks share
only a zero endpoint. At $m=1$ the pattern is exactly `0x010y010`
with $x$ or $y$ true.

## Verification and finite evidence

[FlowOctet](FlowOctet.lean), [FlowLine](FlowLine.lean) and
[FlowTest](FlowTest.lean) prove the claims for `IsPSet L`.
See `threeQuarters`, `nineRows` and `family_if_missing` in
`BCert.Row12.Neighbors`. The [32 axiom reports](apart-axioms.txt)
use only `propext`, `Classical.choice` and `Quot.sound` or subsets.
See the [Lean replay instructions](README.md#verification-and-replay).

[check_apart.py](check_apart.py) independently reads the certificate,
rebuilds the input clauses and checks 4,372 propagation reasons.
Its optional second test uses [fast_check.cpp](fast_check.cpp),
which evaluates the ordinary moves.

```sh
python3 check_apart.py
c++ -std=c++17 -O3 fast_check.cpp -o fast_check
./fast_check 960 > rows.txt
python3 check_apart.py rows.txt
```

For $30\le k\le960$ none of the three words occurred. Among the
38 primes in that range congruent to 11 modulo 12, 191 reached
six changes with `111010101`. This illustrates why the arrangement
matters. These finite checks leave the eventual exclusion open.

Developed by gitfalconhub with Codex and independent agent review.
The [paired-row credits](paired-rows.md) include Ho2ru and UlteriorAI.
The [base definitions](../lean/BacherDefs.lean) are credited to
Sudharsan Rajendiran. See the [frontier credits](README.md)
for related work on the determinant criterion. No priority claim
is made. The two-addition family and the original problem remain open
in this work.
