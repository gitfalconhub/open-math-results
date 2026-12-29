# Counting new one-runs with two earlier words

Write $P(a,b)$ for a loss at the four piles $(1,2,a,b)$ and use
$W_t^k(r)=P(4k,4(2kt+r))$ for $1\le r<k$. Let $V$ count unequal
adjacent pairs without wraparound. For every $k\ge12$ put

$$
q=\lfloor k/3\rfloor,\qquad h=k-2q-2,\qquad c=2+(k\bmod 3).
$$

By the [phase bound](earlier-phase.md) the final word is $F=W_{q+1}^k$.
Use just two readings at time $q$,

$$
v=W_q^k,\qquad U_r=W_q^{k-1}(r+2q)\quad (1\le r\le h).
$$

A one-run is a maximal consecutive stretch of ones.
For each one-run $[s,t]$ in $U$, retain it if both tests pass.

1. All entries of $v$ from $\max(1,s-1)$ through $t+1$ are zero.
2. If $s-1\ge c$, then $U_{s-2}=0$. The start therefore requires 001.

Let $B$ be one if a retained run starts at 1 and zero otherwise.
Let $N$ count the retained runs starting later. Then

$$
\boxed{V(F)\le V(v)+B+2N.}
$$

In particular, the leading run costs at most one. The entire test uses
ordinary positions at the earlier time. An upper run ending at the last
site $h$ still tests $v_{h+1}$.

## Exact accounting

Suppose $v\le w$ pointwise on a finite interval. A new run is a
maximal one-run of $w$ containing no one of $v$. Let $B'$ indicate a
new run starting at the left endpoint and let $N'$ count the other
new runs. Let $M$ count internal gaps between consecutive one-runs of
$v$ filled entirely by $w$. Put $J=1$ if the left site changed to one
and its run meets an old one, and $R=1$ if the right site changed to
one. Use zero for each absent indicator. Then

$$
V(w)+R+J+2M=V(v)+B'+2N'.
$$

Indeed the change in number of one-runs is $B'+N'-M$. Twice the
number of one-runs equals variation plus the two endpoint bits,
including on a single-site interval. The change at the left is
$B'+J$. This proves the identity. [RunIdentity](RunIdentity.lean)
checks it by an edge sum. [RunDiscount](RunDiscount.lean) allows any
necessary test on the starts of new runs.

## Why the tests apply

The [two-input update](suffix-transfer.md) gives
$F_r=v_r\lor A_r\lor C_r$ where, writing $i=2k$ and
$x=(2q+1)i+2r$, the two added bits are $A_r=H_i(x-1)$ and
$C_r=E_i(x-1)$ in [paired-row notation](paired-rows.md).
The upper input there is $F_{k-1}(r+2q)$ padded by zeros. This equals
$U_r$ with the same padding. If $3\mid k$, the final reading of row
$k-1$ already occurs at $q$. Otherwise $q=\lfloor(k-1)/3\rfloor$
and every required upper site lies in the region of suffix agreement.

A side entry $C_r=1$ requires $r\ge2$ and $A_{r-1}=1$, hence cannot start a
new run. Thus a new run starting at $s$ requires $A_s=1$. This
implies $U_s=1$, and $A$ continues through every consecutive one of
$U$ by [Top.extend](FastOutput.lean). If $s>1$, then $A_{s-1}=0$.
[Top.fresh and Top.exclude](EarlierBit.lean) give $U_{s-1}=0$
even at the first edges. From $s-1\ge c$ the
[double-zero argument](opening-bound.md) gives $U_{s-2}=0$ too.
Consequently $s$ starts an upper run. Its whole length is filled.
Even an old one immediately after it would join the filled run,
preventing it from being new. The old site immediately before $s$
is zero when present because $F\ge v$. This proves both tests and
the bound. See [FastTouch](FastTouch.lean) and [FastGuard](FastGuard.lean).

More precisely, let $S$ count rejected upper runs starting after
site 1 and $H$ indicate a rejected upper run starting at 1. With
$w=F$, [earlyWhole](FastRates.lean) gives

$$
V(F)+R+J+2M+H+2S\le V(v)+V(U)+U_h.
$$

Here $V(U)+U_h=U_1+2(N+S)$ and $U_1=B+H$.
The same file proves an arbitrary-window version, `earlySigned`.
Its possible left side-entry cost vanishes at site 1 and from site
$c$ onward.

## How far the two rules can take us

The upper bound is **exact for a relaxed binary problem**. Keep the word $v$,
choose any full runs of $U$ satisfying the start condition in test 2,
and set those sites to one. Each selected run may also set the single
site immediately following it. No other changes are allowed. Extend
$U$ by zeros up to the right endpoint.

The game satisfies these rules. Indeed $A$ cannot begin partway through
a run of $U$. The same fresh-start and extension arguments apply even
when the site already has a one of $v$. The only additional sites $C$
follow selected ones. See [gameOverlay](RunOverlayGame.lean).

Every permitted overlay satisfies the bound by the new-run argument.
Conversely, select all runs retained by tests 1 and 2, taking no optional
extra sites. Each lies within a zero interval of $v$, separated from
every old one by at least one zero. Different chosen runs also have
at least one intervening zero. The last site is unchanged by the
padding. Thus each noninitial selected run adds two changes, and a
selected run starting at 1 adds one. This constructs a maximizing word.

The sharpness theorem is for this relaxation. The game imposes more
equations, so the maximizing word need never occur in an actual row.
The formal proof covers arbitrary length and arbitrary guards on the
noninitial starts. See [the rules](RunOverlayPrice.lean),
[construction](RunOverlayChoice.lean), [optimal](RunOverlayMax.lean)
and [comparison with actual heap positions](RunOverlayGame.lean).

## Consequences for good sets

At odd $k$, mark each $1\le r<k$ coprime to $k$ with even least positive
inverse modulo $k$. Let $D$ count the parity changes between successive
marks. With $C=V(v)+B+2N$ the [finite partner count](variation.md) gives
at least

$
\max(0,\lceil(D-C)/2\rceil)
$

distinct successful residues. Each gives a fourth heap which, together
with $1,2,4k$, passes the losing-position test on every nonempty subset.
The Lean result uses the equivalent [game definition of a mark](PartnerMarks.lean).

A sufficient condition for an infinite family of pairwise compatible
additions to $1,2$ would be the following. For all sufficiently large
odd primes $p$ and every positive $m$, find a positive $t$ with
$k=p^{mt+1}$ and $10C<3(k-2)$. This uses the [one-third theorem](third.md).
See [companions, courses and powers](RunOverlayTarget.lean). Such a
uniform estimate is still open. The original question also asks about
subsets involving more than two additions.

## Finite check

The existing legal-move generators [fast_check.cpp](fast_check.cpp)
and [twin_moves.cpp](twin_moves.cpp) supply both readings and an
independent export of the final words. With assertions enabled,

~~~sh
c++ -O3 -std=c++17 fast_check.cpp -o fast_check
c++ -O3 -std=c++17 twin_moves.cpp -o twin_moves
./fast_check 960 > fast960
./twin_moves 960 > twin960
python3 check_fast_rates.py fast960 twin960
python3 check_run_max.py fast960 twin960
~~~

The [checker](check_fast_rates.py) also accepts a larger second table.
The recorded check used it through 1760. Across $12\le k\le960$,
831 of 6,960 noninitial upper runs passed both tests. Of 498 initial
upper runs, 28 passed. The price $V(v)+B+2N$ was below 30% of $k-2$
from row 34 through 960, below 24% from 35 and below 20% from 117.
The final and earlier lower words agreed at all 460,265 tested sites.
The checker separately exercised the identity on all 9,840 ordered
pairs $v\le w$ of lengths 1 through 8. No asymptotic numerical rate
or solution to the [pair question](third.md) follows from these checks.

The [second checker](check_run_max.py) encodes the two words as integers.
It constructs the maximizing word and compares its variation with the
formula. It also exhausts all lower and padded upper words through length
7, with every choice of the guard at noninitial starts. In those 27,282
binary problems it examined all 139,946 choices of runs and optional
extensions. Each maximum equalled the formula.

Across the 474 odd indices in the tested game range, the lower bound
on successful residues was positive at 465 indices. Summing the
row-by-row guarantees gives 18,967 successes. A direct check of the
final bits at marked sites finds 46,598. Among primes in the tested
range only 19 and 31 had a zero guarantee from this bound. A zero
guarantee leaves the actual question at that row undecided.

See the [45 axiom reports](fast-rates-axioms.txt) and the
[replay instructions](README.md#verification-and-replay). The axiom
checks cover the general implications. The specific table counts and
the exhaustive small-word experiment are separate computations.

Work by gitfalconhub with Codex and independent agent analysis.
The [underlying row work](paired-rows.md) credits Ho2ru and UlteriorAI.
The [game definitions](../lean/BacherDefs.lean) are credited to
Sudharsan Rajendiran. [Roland Bacher](https://mathoverflow.net/questions/401753)
posed the problem. No priority claim is made.
