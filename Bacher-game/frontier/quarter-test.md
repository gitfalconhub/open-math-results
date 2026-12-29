# A quarter test one step before the final answers

For Roland Bacher’s [game based on the Euclidean algorithm](https://mathoverflow.net/questions/401753),
let $P(a,x)$ mean that $(1,2,a,x)$ is losing for the player to move.
Read the words on the ordinary sites $1\le r<k$,

$$
 W^k_t(r)=P(4k,4(2kt+r)),\qquad
 q=\lfloor k/3\rfloor,\qquad v=W^k_q,\quad F=W^k_{q+1}.
$$

Here $F$ is the final reading by the [phase theorem](earlier-phase.md)
and [sampling identity](FastProject.lean).
Write $V(v)$ for the number of changes between consecutive bits, with
$k-2$ edges and no wraparound.

Let $\mathcal F$ mean that there exists a strictly increasing infinite
sequence of integers above 2 such that any **two** additions together with
1 and 2 make all fifteen nonempty subsets losing positions.
Bacher’s full question requires all nonempty finite subsets.

## The new test

**If $\mathcal F$ fails**, for every integer $X\ge1$ there are
arbitrarily large odd primes $p$ for which one can fix $m>0$ such that,
for **every** positive $t$ and $k=p^{mt+1}$,

$$
 \boxed{(99X+1)V(v)>25X(k-2).}
$$

At $X=1$ the earlier word must already change on **more than
one quarter** of its edges. The rate can be taken arbitrarily close
to $25/99$ from below. An upper bound of one quarter along at least
one such power for every sufficiently large odd $p$ and every $m>0$
would prove $\mathcal F$. That upper bound remains open.

The [18-site argument](packing.md) controls the number of new runs in
the final update. Here we use where they are *needed*. An odd zero
between two even ones prevents the final update from supplying both
ones. A five-state count uses these conflicts even when they overlap.

## From the game to four letters

On the relevant prime powers, a mark means that the residue has
a multiplicative inverse whose representative in $[1,k-1]$ is even.
The [progression and determinant arguments](third.md) under failure
of $\mathcal F$ force a marked odd site of $F$ to be zero and a
marked even site to be one. For the local implication we need only
these forced values on the interval under consideration.

Choose an even start $a\ge4$, $a+2n<k$, $k\ge12$. In cell $i$ read
the sites $r,r+1,r+2$ with $r=a+2i$. Put $z=1$ for a mark at $r+1$
and $d=1$ for a mark at $r+2$. The four letters are $00,01,10,11$
in that order. At either endpoint let $x=(B,v)$ where $B$ is the
actual final fill bit of [FastTouch](FastTouch.lean). Write $x,y$
for the two states and $x_v,y_v$ for their earlier bits.

* If $d=1$, either $y_B=1$ or $y_v=1$. Beyond the small left boundary
  there is no other way to get a final one.
* If $z=1$, the middle earlier bit and middle fill are both zero.
  Both endpoint fills cannot be one. The left fill would give an
  upper one, while the right fill would be a start and would require
  that exact upper bit to be zero by [earlyMark](FastGuard.lean).

The true number of changes across the two edges is therefore at least

$$
 c(z,x,y)=
 \begin{cases}
 x_v+y_v & z=1, \\
 [x_v\ne y_v] & z=0.
 \end{cases}
$$

See [SweepGame](SweepGame.lean) for the deduction with actual positions.

## Finite certificate

Start at state 0. Each table entry gives the next state and the amount
charged. The columns of the credit vector use the four endpoint values
$(B,v)=00,01,10,11$.

| State | 00 | 01 | 10 | 11 | Credit | Bias |
|---|---|---|---|---|---|---|
| 0 | 0,0 | 1,0 | 2,0 | 3,0 | 0 0 0 0 | 0 |
| 1 | 0,0 | 1,0 | 2,0 | 1,1 | 3 0 0 0 | 2 |
| 2 | 2,0 | 3,0 | 2,0 | 3,0 | 0 1 0 1 | 1 |
| 3 | 2,0 | 3,0 | 2,0 | 4,1 | 3 1 0 1 | 5 |
| 4 | 4,0 | 4,0 | 2,1 | 3,1 | 1 0 1 0 | 10 |

For each allowed edge with transition $s\to j$ and charge $e$,

$$
 e+C_j(y)\le C_s(x)+c(z,x,y).
$$

All initial credits vanish and all final credits are nonnegative. The
total charge in any complete window is at most its earlier changes.
The bias $b$ satisfies the other finite identity

$$
 \sum_{(z,d)}(11e+b_j)=4(2+b_s).
$$

Consequently, for all $4^h$ strings of $h$ letters with equal weight,
the mean total charge is at least $(2h-10)/11$. This uses $b_j\le10$.
Both table checks use Lean kernel reduction in
[SweepPlain](SweepPlain.lean). The [mean](SweepAverage.lean),
[overlap count](SweepCount.lean) and [credit calculation](SweepBudget.lean)
work for arbitrary finite scan tables satisfying the stated hypotheses.

## From finite words to the whole row

Restrict the earlier [pattern count](PatternCount.lean) to starts
of the required parity. Use a physical span of $2n$. If at least
$(4A+3)2n/(4A+4)$ starts are safe, deleting at most $n$ starts
of the wrong parity still leaves at least $(2A+1)n/(2A+2)$.
All translations in the proof are even. For each fixed $A,h$,
the resulting count of each letter pattern of length $h$ is at
least $An/((A+1)4^h)$ in the eligible intervals, once the prime
is large enough. The proof handles both ends of the interval
in [SweepOdd](SweepOdd.lean) and [SweepWords](SweepWords.lean).

Sum the window bills. Each two-edge cell belongs to at most $h$
windows. In particular, for $M\ge1$ and $A=h=22M+10(11M+1)+1$
one gets

$$
 (11M+1)V(v; a,2n)\ge 2Mn.
$$

[SweepRows](SweepRows.lean) proves this for the indicated even starts
and $n^D\ge k$, together with the [one-third bound](third.md) for $F$
on the same rows. The progression and exponent step can be fixed
before choosing $M$. No statistical assumption about the answers to
the game is used.

For the whole word take $D=2$ and $k\ge144$. Set
$b=k-2q$, $n=\lfloor(b-4)/2\rfloor$. Use the new estimate from
site 4 to $4+2n$ and the earlier one-third estimate on $[b,k-1]$,
where $v=F$. The two sets of edges are disjoint. Their lengths give

$$
 25M(k-2)\le(99M+33)V(v)+60M .
$$

Taking $M=66X$ and $k-2\ge600(X+1)$ gives the stated strict inequality.

## Verification and attribution

[SweepQuarter](SweepQuarter.lean) establishes `BCert.Sweep.near` and
`BCert.Sweep.from_quarter` for `IsPSet L`. The
[27 axiom reports](sweep-axioms.txt) use only `propext`,
`Classical.choice` and `Quot.sound` or subsets.
Use the [Lean replay instructions](README.md#verification-and-replay).
The independent [Python check](check_sweep.py) compares the scan
with a shortest-path calculation on the relaxed endpoint rules.

```sh
python3 check_sweep.py
```

Developed by gitfalconhub with Codex. Independent agent analysis used
a greedy matching of groups between marked zeros and a second calculation
with minimum costs. The [base game statements](../lean/BacherDefs.lean)
credit Sudharsan Rajendiran. See the [paired rows](paired-rows.md)
for the work of Ho2ru and UlteriorAI, and the [frontier credits](README.md)
for related work including the determinant criterion. No priority claim
is made. Both the two-addition family and the original problem remain
unresolved by this test.
