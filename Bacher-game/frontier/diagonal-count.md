# Counting changes by tracking diagonal runs of rises

This is a variation bound for [Bacher’s game](https://mathoverflow.net/questions/401753).
It applies to **every ordinary interval, at every starting time**
$s\ge1$ up to the final reading. The formula uses one reading of
the target row, together with the preceding row. A rise there can
shift one site to the left at each step. The main saving is that
only the first rise on such a diagonal needs to be counted.

## The bound

Write $P(a,b)$ for a loss on the four piles $1,2,a,b$ and put

$$
 E_i(x)=P(2i,2x),\quad H_i(x)=P(2i,2x+1),\quad
 D_i(x)=P(2i+1,2x+1),\quad Z_i=D_i\lor H_i .
$$

Take $k\ge5$, $i=2k$, $m=i-1$, $1\le a\le a+n<k$.
Fix $1\le s\le T$. The formulas work for an arbitrary ending
time $T$. To read the final answer take $T=1+\lceil k/3\rceil$.
For $e\ge0$ use

$$
 y_j(e)=2ji+2(a+e),\quad Q_j(e)=E_i(y_j(e)),\quad B_j(e)=E_m(y_j(e)).
$$

The ordinary edges are $0\le e<n$, in physical left-to-right order.
$Q_j(e)$ is $W_j(a+e)$ in the [earlier reading convention](moving-time.md).
A real drop is $Q_j(e)Q_j(e+1)=10$ on an ordinary edge. An auxiliary
rise $R_j(e)$ means $B_j(e)B_j(e+1)=01$. Rises may also be used on
the extension to the right, up to $e<N_j=n+T-j$. Write $[A]$ for
the indicator of a statement.

Define the integer $U$ by adding three counts.

1. At time $s$, count edges $0\le e<N_s$ having a real drop or
   an auxiliary rise. An edge with both counts once.
2. For each $s\le t<T$ put $x=y_{t+1}(0)-i$. Add one if $Z_m(x-1)=1$
   and at least one of $E_m(x)=1$, $Z_m(x-3)=0$, $Z_m(x-2)=1$ holds.
3. For $s\le t<T$ and $0\le e<N_{t+1}$ put $x=y_{t+1}(e)-i$.
   Count the edge once if any of the following conditions holds.
   * $R_{t+1}(e)$ holds and $R_t(e+1)$ fails.
   * $e<n$ and $Z_m(x-1)Z_m(x+1)=01$.
   * $e<n$, the three $Z_m$ entries at $x-1,x,x+1$ are all one,
     and $E_m(x+i)$ or $E_m(x+i-2)$ is one.

If $V(Q_T)$ counts unequal neighbors among the $n$ ordinary edges,
then

$$
 \boxed{V(Q_T)+[Q_T(0)]\le 2U+[Q_T(n)].}
$$

In particular $V(Q_T)\le 2U+1$, with no endpoint readings needed.
There is a sharper version retaining a nonnegative count of unused
units on the left. See [RightUpstream](RightUpstream.lean), especially
`estimate`, `directed` and `terminal`.

## Why each rise need only enter once per diagonal

Keep a rise at $(j,e)$ if, following $(j+1,e-1),(j+2,e-2),\ldots$
through consecutive rises, one reaches a real drop at or before $T$.
The starting edge itself can qualify. Let $C_j(e)$ indicate a real
drop or a kept rise, with overlaps counted once. At $T$ the $C_T$
are exactly the real drops. A kept rise with a preceding rise at
$(j-1,e+1)$ has that rise kept as well.

At the step $t\to t+1$ set $x=y_{t+1}(e)-i$. Use one additional bit

$$
 A(e)=[e<n,\ Q_{t+1}(e)=1,\ Q_t(e+1)=0,\ Z_m(x-1)=1].
$$

At each $e<N_{t+1}$ compare

$$
 d_e=C_{t+1}(e)+A(e+1),\qquad c_e=C_t(e+1)+A(e).
$$

The two terms of $d_e$ cannot both occur. A real drop gives a right
zero. A kept rise gives the same zero by vertical exclusion at that
site. Hence $d_e\le1$. We show that $d_e=1,c_e=0$ requires one of
the tests in count 3.

* A kept rise must start a diagonal, since a preceding rise would
  give $C_t(e+1)=1$.
* At a real drop without a kept rise, $R_{t+1}(e)$ is absent.
  Without a rise in the $Z_m$ projection, [the drop lemma](DropPair.lean)
  forces $Q_t(e+1)=0$ and $Z_m(x-1)=1$, giving $A(e)=1$.
* Suppose $A(e+1)=1$. Then $e+1<n$ and $Q_t(e+2)=0$.
  Since $C_t(e+1)=0$, also $Q_t(e+1)=0$. Without the projected rise,
  both $Z_m(x-1)$ and $Z_m(x+1)$ are one. Since $A(e)=0$,
  $Q_{t+1}(e)=0$. Thus the current word rises across the edge.
  [The exit rule](GapExit.lean) forces $Z_m(x)=1$, and
  [the three-column rule](GapTriple.lean) forces at least one of
  $E_m(x+i),E_m(x+i-2)$ to be one. This is the last test.

At the left boundary compare $d_*=A(0)$ and $c_*=C_t(0)$.
An excess requires $Q_t(0)=0$, since otherwise the old first edge
was a real drop. The [leading-site lemma](DropPair.lean) now gives
count 2. At the far end $A(N_{t+1})=0$.

Sum the identities $d+(c-d)_+=c+(d-c)_+$, including the boundary.
All internal $A$ bits cancel, and the old edges are used exactly
once because $N_t=N_{t+1}+1$. Summing over time gives

$$
 \#C_T+\sum(c-d)_+=\#C_s+\sum(d-c)_+ .
$$

The right side is at most $U$. The identity
$V(Q_T)+[Q_T(0)]=2\#C_T+[Q_T(n)]$ proves the stated bound.
The exact equality is [RightAnswer.account](RightAnswer.lean).
[RightLedger](RightLedger.lean), [RightSum](RightSum.lean),
[RightTrail](RightTrail.lean) and [RightTime](RightTime.lean)
prove the counting argument. [RightGeometry](RightGeometry.lean)
and [RightGame](RightGame.lean) derive its hypotheses from the game.
[RightStart](RightStart.lean) and [RightEnvelope](RightEnvelope.lean)
handle the prices, including a separate bound for the left boundary.

## One concrete test

Take $a=1$, $n=k-2$, $s=\lceil k/7\rceil$ and the final $T$.
Suppose that for every sufficiently large prime $p\equiv1\bmod6$
and every integer $m>0$, at least one $k=p^{mt+1}$ with integer
$t>0$ satisfies $7U\le k-2$. Then there is an infinite increasing
sequence above 2 whose **every two** terms, together with 1 and 2,
have all 15 nonempty subsets losing.

Indeed, in the absence of such a sequence, the [one-third theorem](third.md)
in a refined residue class would force $U$ to have density at least
$M/(6M+1)$ for each fixed positive integer $M$ on the corresponding
large prime powers, with strict inequality. [RightPower](RightPower.lean)
gives the order of the quantifiers and the interval version.
[RightSeventh](RightSeventh.lean) proves the stated sufficient test.
The bound on $U$ for unbounded primes remains open. The original
problem asks about subsets of every finite size.

## Checks

See [replay instructions](README.md#verification-and-replay) and
[the axiom report](flow-axioms.txt). The 32 printed endpoints in
the twelve new modules depend only on a subset of `propext`,
`Classical.choice` and `Quot.sound`. The [C++ test](check_flow.cpp)
evaluates moves from the original small positions. It checks the
local rules, the exact count with unused units, and the estimate.
[The summary script](check_flow.py) checks the output and reports
the range of the finite test.

```sh
c++ -O3 -std=c++17 check_flow.cpp -o check_flow
./check_flow 960 > flow.txt
python3 check_flow.py flow.txt
```

For $5\le k\le960$ this covers 43,119 choices of row, interval
and ending time, 674,121 choices including the starting time, and
214,935,464 individual edge steps. The smaller cases $k\le30$ use
every ordinary interval and every pair of times up to the final
reading. The remaining cases use three intervals per row and every
starting time.

For all 926 whole rows with $35\le k\le960$, the fixed reading
$s=\lceil k/7\rceil$ gave $U\le (k-2)/8$. The largest ratio was
$5/40$ at $k=42$. The early and final words differed in 36 of
these rows. At a more aggressive choice of time the distinction can
be large. At $k=883$, starting at $s=115$, 242 answers changed
before the final reading. The initial count was 51 and the remaining
price was 61, bounding the final 56 changes by 225. For comparison,
one third of the 881 edges is more than 293. The finite calculation
does not establish an asymptotic bound.

Work by gitfalconhub with Codex, including separate analyses of the
diagonal rises and overlap cases. The [game definitions](../lean/BacherDefs.lean)
credit Sudharsan Rajendiran. See the [paired-row credits](paired-rows.md)
for Ho2ru and UlteriorAI and the [one-third proof](third.md) for the
arithmetic background. We make no priority claim.
