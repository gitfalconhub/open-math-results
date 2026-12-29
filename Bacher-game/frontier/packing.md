# An 18-site bound on the last update in Bacher’s game

For the losing bit $P(a,x)$ of $(1,2,a,x)$, set

$$
W_t^k(r)=P(4k,4(2kt+r)),\quad q=\lfloor k/3\rfloor,\quad
v=W_q^k,\quad F_k=W_{q+1}^k.
$$

The [phase theorem](earlier-phase.md) and [sampling identity](FastProject.lean) make $F_k$ the final reading.
Write $V$ for the number of adjacent changes on sites $1$ through
$k-1$ without a cyclic edge. For every $k\ge12$,

$$
\boxed{
 V(F_k) \le V(v) +
 \min\left\{\left\lfloor\frac{4k+238}{27}\right\rfloor,
                  4+2\left\lfloor\frac{k}{12}\right\rfloor\right\}.}
$$

The first allowance has leading coefficient $4/27$.
The second is the [previous estimate](common-bound.md) and
can give a better integer bound for short rows.
Neither summand controls the changes already present in $v$.

## Interval and prime-power versions

On any interval $[a,a+n]$ with $1\le a\le a+n<k$, put
$b=2(q+1)$, $h=k-b$ and $m=\min(n,\max(0,h-a))$.
On that interval one has

$$
9\,V(F_k)\le9\,V(v)+4m+86.
$$

The interval form also holds with a nonnegative saving on the
left for $k$ not divisible by three. This saving is nine times
the sum of the right-end addition, the left-end addition connected
to an old one, and twice the number of entirely filled internal
gaps. These are the [signed terms](fast-rates.md).

Here is one consequence for the game. Call **Family** the existence
of an infinite increasing sequence above two such that any two
entries together with 1 and 2 make all 15 nonempty subsets losing
positions. If Family fails, there are arbitrarily large odd primes
$p$ for which some $m_0>0$ has the following property **for every
positive** $t$:

$$
 k=p^{m_0t+1}\quad\Longrightarrow\quad
 50\,V(W_{\lfloor k/3\rfloor}^k)>9(k-2).
$$

So the earlier reading must itself change on more than 18 percent
of the edges of all those rows. The proof uses the
[one-third obstruction](third.md) with its parameters $D=2$ and
$M=100$, on the full word at $k\ge2500$. It remains open whether the earlier reading can have this many changes
along such a sequence. Family concerns pairs of additions.
Bacher’s original problem requires all finite nonempty subsets.

## Why 18 sites help

The last update only adds ones on an initial segment ending at
$h$. Count a rise at edge $r$ if the run it starts at $r+1$ has
no old one in the interval. Call the count $N$ and let $J=1$
if such a run begins at the left endpoint, with $J=0$ otherwise.
The [exact identity](RunIdentity.lean) charges $J+2N$ before savings.

For $k$ not divisible by three, let $i=2k=3b-\eta$ where
$\eta=4$ or $2$. In the [paired-row notation](paired-rows.md)
put $u_s=(b-1)i+2s$ and $B_s=D_{i-1}(u_s-2)$.
This is also $H_i(u_s-1)$ by [FastTile](FastTile.lean).
An edge $r=s-1$ counted by $N$, with $s+2\le a+n$, requires

$$
 B_{s-1}=0,\quad B_s=1,\quad
 v_{s-1}=v_s=v_{s+1}=0,\qquad
 B_{s+1}=1\Longrightarrow v_{s+2}=0.
$$

The last implication matters. If the fill persists and the next
site is an old one, the entire run is connected to that old one.
[PackGame](PackGame.lean) derives these tests from the original game.

**Local theorem.** If $18\le s\le h-18$, at most four of the
18 sites $s,\ldots,s+17$ can pass the displayed tests. The tests
are necessary conditions, so this bounds even hypothetical starts
meeting those local constraints.

### How the finite proof covers every eligible row

The local coordinates $(a',t,z)$ describe row $i-a'$ and column

$$
 x=(b-1-t)i+2s+z-24.
$$

For each coordinate used as a recurrence center, two integer
inequalities in [PackGrid](PackGrid.lean) ensure

$$
 \lfloor x/(i-a')\rfloor=b-1-t+\lfloor a'/3\rfloor.
$$

Indeed the remainder is
$2s+z-24+(a'\bmod 3)b+\lfloor a'/3\rfloor(a'+\eta)-a'(t+1)$.
The lag at row $i-a'$ moves to $(a',t+1,z+a')$.
The lower and upper margins enforce strict positivity and the
upper bound on the remainder. They imply $b\ge72$.
[PackPhases](PackPhases.lean) checks when parity or a settled
row rule follows, including the pre-settling diagonal toggle.
[PackStencil](PackStencil.lean) and [PackRules](PackRules.lean)
supply all propositional inputs from the paired row equations.

[PackPulse](PackPulse.lean) introduces the six start tests and
the prefix-count predicates. Assume the 18 sites pass at least
five times. [PackEighteen](PackEighteen.lean) refutes this assumption
using 5,081 atoms, 7,699 input clauses and 4,517 derived clauses.
CaDiCaL located propagation hints. [PackReplay](PackReplay.lean)
reconstructs a Lean term from the integer lists, discharging each
clause by its rule and deriving the empty clause. A verdict by the
solver is never a hypothesis of the theorem.

### Accounting for both ends

By [StartSpacing](StartSpacing.lean) and [PackCount](PackCount.lean),
starts are at least three sites apart, with a possible one-site
shortfall in the first gap from edge 1.
The first $m$ edges suffice since the fee vanishes from $h$ onward.
Set aside the last two of those edges, or all if there are fewer,
so every remaining rise has its two sites of lookahead.
Set aside the initial part on edges below 17 as well.
The middle has length $\ell$.

Partition this middle into blocks of 18 and at most one shorter
block. A shorter block of length $u$ can be covered by a full
18-site test, moving the test left near the end of the allowed
region. It costs at most $\min(4,\lceil u/3\rceil)$ starts.
Hence its ninefold cost is at most $2u+16$. Full blocks cost at
most four, so the middle costs at most $(2\ell+16)/9$ starts.
When $h<36$ the elementary gap estimate suffices.

The last two edges cost at most one start. For a nonempty
middle, the initial part has length $p=\max(0,17-a)$ and its
count $X$ satisfies $9(J+2X)\le4p+44$. If $J=1$ the first edge
cannot be another rise. These charges give the constant
$44+32+10=86$. [PackBorder](PackBorder.lean) also checks an empty
middle and [PackPrice](PackPrice.lean) combines the terms.
For multiples of three the previous [one-interval estimate](isolated-drop.md)
already gives an increase of at most two for $k\ge15$.
Finally $3m+5\le k$ proves the whole-row bound.

## Verification and credit

[PackTarget](PackTarget.lean) gives `window`, `uniform`, `full`
and `earlyEighteen` for `IsPSet L`.
See the [43 axiom reports](packing-axioms.txt) and the
[replay instructions](README.md#verification-and-replay).
The reports contain only `propext`, `Classical.choice`, `Quot.sound`
or subsets thereof. A separate Python checker takes no SAT library.
It reinterprets the integer lists, checks concrete instances of the
row coordinates and replays every unit-propagation proof step.

```sh
python3 check_packing.py
```

Work by gitfalconhub with Codex, including agent analysis of short
gaps and prior exploratory work with the Antigravity desktop app.
[Roland Bacher](https://mathoverflow.net/questions/401753) posed the
original problem. The [paired-row discussion](paired-rows.md)
credits Ho2ru and UlteriorAI. The [Lean game definitions](../lean/BacherDefs.lean)
are credited to Sudharsan Rajendiran. No priority claim is made.
