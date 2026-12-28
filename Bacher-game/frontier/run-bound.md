# An earlier word bounds the number of changes

For every $k\ge8$ the answer word in [Roland Bacher's game](https://mathoverflow.net/questions/401753)
has at most as many runs of ones as an auxiliary word measured along a particular
sequence of observation times. **Only the earlier rows of odd-odd outcomes
choose the times.** Reading the word at those times still uses the target row.

The theorem covers the whole word, including the region on the right
where a quotient changes parity. It gives an unconditional comparison.
The numerical rate below is a finite observation.

## Result

Let $P(a,b)$ denote a losing position on heaps $1,2,a,b$. Put
$i=2k$, $T=\lceil k/3\rceil+1$ and define

$$
 E_i(j)=P(2i,2j),\qquad H_i(j)=P(2i,2j+1),\qquad D_i(j)=P(2i+1,2j+1).
$$

Write $W_n(r)=E_i(2in+2r)$ for $1\le r<k$.
The [earlier observation theorem](earlier-rows.md) gives the ordinary
answer word $F_k=W_T$. Let $V$ count changes on the $k-2$ edges, without
wrapping around. For a binary word $z$ let $R(z)$ count its runs of ones.

For the cut $c$ defined below put $z(r)=W_{c(r)}(r)$. Then

$$
 \boxed{V(F_k)+F_k(1)+F_k(k-1)\le 2R(z).}
$$

In particular $R(F_k)\le R(z)$. The cut can equal the final time. The same comparison holds for every
later cut of the permitted shape, and on each interval $[a,b]$ with
$1\le a\le b<k$ and $a+T\le k$, using the two actual endpoint bits.
See [RunPeak](RunPeak.lean), in particular `whole_profile` and `after_profile`.

### How to choose the cut

For each $1\le n<T$ and $1\le r<k$ put $x=(2n+1)i+2r$, $y=x+i$.
Flag $(n,r)$ if **any** indicated $D$ entry is one. Each listed column
is tested in the row at the left of its line.

| Row | Columns when $n+r<k$ | Columns when $n+r\ge k$ |
|---|---|---|
| $i-1$ | $x-2,x-4$ | none |
| $i-2$ | $x-1,x-3$ | $x-5,x-3,y-3,y-1$ |
| $i-3$ | $x-2,x$ | $x-4,x-2,y-2$ |
| $i-4$ | $x-1$ | $y-1$ |

The row and column of every tested entry have opposite parity.
Write $h(u)$ for one plus the last flagged time in column $u$, or
1 if there was no flag. Set

$$
 c(r)=\max\bigl(1,\max_{1\le u<k}\{h(u)-\max(0,r-u)\}\bigr).
$$

This is the pointwise least cut satisfying
$1\le c(r)\le T$, $c(r+1)\le c(r)\le c(r+1)+1$ and $c(r)\ge h(r)$.
Each flag imposes its own lower bound on all sites to its left, and
that lower bound falls by at most one per step to its right.
[RunEnvelope](RunEnvelope.lean) proves both assertions.
A suffix maximum followed by a forward pass computes the cut in linear
time once $h$ is known.

## Why the bound holds

**Counting runs.** For adjacent observation times write $f=W_n$ and
$g=W_{n+1}$. At site $r$ the only two interior events we need are

1. $g(r-1)=0$, $g(r)=1$, $f(r)=0$.
2. $g(r-1)=1$, $g(r)=0$, $f(r)=f(r+1)=1$.

A step can create a run only at a cost accounted for by these events or
a rise at the left endpoint. To see this define
$U_f(r)=[f(r)=0,f(r+1)=1]$ and
$Q(r)=[f(r)=f(r+1)=1,g(r)=0]$.
Then

$$
 U_g(r)+Q(r+1)\le U_f(r)+Q(r)+[\text{event at }r+1].
$$

If $U_g(r)=1$, either the first event holds or $f(r+1)=1$. In the
latter case $U_f(r)$ or $Q(r)$ pays. If $Q(r+1)=1$, the same two
terms pay except when $f(r)=g(r)=1$, which gives the second event.
The two terms on the left cannot both be one. Sum the inequality and
use $R(f)=f(a)+\sum U_f$. [RunStep](RunStep.lean) proves even the
version requiring $f(r)=1$ in the second charge on this edge.

**Why a flag is necessary.** On the left, [Hollows](Hollows.lean) and
[GameWindows](GameWindows.lean) rule out the first and second events
respectively in the absence of the seven indicated entries.
For the right region use the [exact two-step rule](five-bits.md).
The first event requires $E_i(x-1)$ or $H_i(x-1)$.
The quotient by $i-2$ is even at both $x-4$ and $x-2$.
In the absence of the four indicated $x$ entries the odd-odd rule
forces $D_{i-2}$ at both positions. This rules out both possible
causes of the first event by [FlowCopy](FlowCopy.lean).

The second event requires $E_{i-1}(y)=1$. Here the quotient of $y-1$
by $i-1$ is odd. Put $Z_j=D_j\lor H_j$. If the four indicated $y$
entries vanish, the odd-odd rule gives $Z_{i-2}(y-2)=1$ and the
odd-odd and mixed rules give $Z_{i-2}(y-1)=0$. These force a reset
at $y$ in row $i-1$, a contradiction. [TailEvent](TailEvent.lean)
verifies the quotients, including $n+r=k$. [RunGame](RunGame.lean)
joins the two regions to the ordinary moves.

**Different times at neighboring sites.** At time $n$ use the word
$w_n(r)=W_{\max(n,c(r))}(r)$. It begins at $z$ and ends at $F_k$.
A site still waiting at the cut cannot incur either charge. At an
active site $r$, we have $c(r)\le n$, $c(r-1)\le n+1$ and
$c(r+1)\le n$. Thus every entry used in the two events is the
actual value at the needed time. Both events are impossible after
the last flag. There is no boundary rise at $a$ because $a+T\le k$
puts the boundary in the left region. On the rightmost edge a
right-neighbor value beyond the word causes no issue, since the
right-region proof excludes the second event without that value.
[Stair](Stair.lean) proves the bound with all later charges retained,
and [StairFree](StairFree.lean) gives the zero-charge case.

### What is still needed

[The earlier arithmetic result](third.md) implies that, if an infinite
family of pairwise compatible additions to 1 and 2 does not exist,
certain rows must have nearly one change in three. Thus it suffices, for
each sufficiently large odd prime $p$ and each positive $m$, to find
$t>0$ such that $k=p^{mt+1}$ satisfies $20R(z)<3(k-2)$.
[RunPeak](RunPeak.lean) proves the general interval criterion
`family_from_profile`. The needed asymptotic estimate is open.
Even a proof of pair compatibility would leave the tests with three
or more additions in Bacher's original question.

## Reproducible checks

The ordinary-move calculation reached $k=960$. Over the 953 rows
$8\le k\le960$ the cut never exceeded $\lfloor T/2\rfloor$. In 352
rows the cut word differed from the answer, and in 168 it had strictly
more runs of ones. For example at $k=619$, $T=208$ and the cut falls
from 84 to 81. The two words differ in 22 places, with 26 versus 25
runs of ones. Reading at the single time $\lfloor T/2\rfloor$ gave
the final answer at every site throughout this test. Whether that
last equality holds in general is open.

* Every $35\le k\le960$ satisfied $2R(z)<0.30(k-2)$.
* Every $117\le k\le960$ satisfied $2R(z)<0.20(k-2)$.
  At $k=116$ the ratio was $24/114$.

Reproduce these values from the directory containing the sources.

```sh
c++ -O3 -std=c++17 run_check.cpp -o run_check
./run_check 960 > rows.txt
python3 summarize_runs.py rows.txt
```

The [checker](run_check.cpp) evaluates ordinary moves with deletions
and ties. It checks the local implications, compares the two-pass
construction with the maximum formula through 128, and verifies the
run inequality. The [summary](summarize_runs.py) checks the thresholds.
These are finite calculations, separate from the proof.

See the [axiom reports](runs-axioms.txt) and
[replay instructions](README.md#verification-and-replay). The work
uses the [earlier paired-row analysis](paired-rows.md), including
the work of Ho2ru and UlteriorAI credited there. See the
[arithmetic context](quarter.md) for the distinct number theory
inputs. Work by gitfalconhub with Codex, independent agent checks and
exploratory discussion of public mathematics in the Antigravity app.
No priority claim is made.
