# Bounding changes by reading overlapping intervals

An undecided bit in an early reading may control several final answers.
Keeping that dependence gives a stronger test for
[Roland Bacher's game](https://mathoverflow.net/questions/401753).

* For every $k\ge5$ each final answer is the conjunction of an interval
  of earlier bits. The left endpoints of the intervals are nondecreasing.
* Four greedy passes suffice to compute the **exact maximum** number of
  changes when undecided early bits are filled independently.
* This maximum bounds the actual number of changes. It is always at
  most the [previous bound](narrow-strips.md) at the same scan width.

The first statement is about the game. Exactness in the second is
about the allowed fillings. Some such fillings need never occur in a game.
The uniform rate needed in [the arithmetic argument](third.md) is open.

## From game positions to intervals

Use [the notation and update proved here](fixed-drops.md), including
$i=2k$, $T=1+\lceil k/3\rceil$, $1\le r<k$ and the last exceptional times
$h_r$. Write $N_j=E_{i-1}(j)$ and $W_q(r)=E_i(2iq+2r)$.
A site $r$ requests its left neighbor at time $q$ when
$N_{2iq+2r-1}=0$. Take the following reading times

$$
 c_1=\max\big(\{h_1\}\cup\{q\mid 1\le q\le T,\ N_{2iq+1}=0\}\big),\qquad
 c_r=\max(h_r,c_{r-1}-1)\quad(r\ge2).
$$

Let $z_r=W_{c_r}(r)$. For $c_r\le n\le T$ define $B_n(r)$ recursively
by site. At site 1 take 1. At any later site take $r$ if there is no
request in $c_r<q\le n$. Otherwise take $B_q(r-1)$ for the **last**
such request. Then

$$
 W_n(r)=\bigwedge_{j=B_n(r)}^{r} z_j,\qquad
 F(r)=W_T(r),\qquad B(r)=B_T(r).
$$

Indeed, after $c_r$ the bit can only decrease. Each request reads its
neighbor at a time $q\ge c_{r-1}$, so the last request implies every
earlier one in this range. At site 1 there is no request after the cut.
Induction on $r$ now gives the formula. For fixed $r$ the starting index
can only decrease with $n$, since later requests replace earlier ones.
In particular $B_T(r-1)\le B_T(r)$, also when there was no request.

The [last-request lemma](OneRequest.lean), [index order](ReadInterval.lean)
and [exact reconstruction](IntervalExact.lean) are applied to the ordinary
game in [IntervalGame](IntervalGame.lean). The reading can differ from
the final word. At $k=13$ they are `111111010000` and `111111000000`.

Three consequences illustrate the information preserved by the intervals.

1. A drop after $r$ occurs exactly when all inputs in $[B(r),r]$ are one
   and $z_{r+1}=0$. This gives the formula in `exactChanges`.
2. If two final ones at $a<b$ enclose a zero, then $B(b)>a+1$.
   Otherwise their two intervals cover every intervening interval.
3. If a final 101 ends at $b$, then $B(b)=b$. There was no request
   at that site after $c_b$. See `no_request` for the resulting
   constraint on the preceding row at **every** later time.

## A sharp test for uncertain inputs

Let $L$ be the sites forced to one and $U$ those allowed to be one,
with $L\subseteq U$. Identify a binary word with its set of ones.
For an arbitrary $L\subseteq z\subseteq U$ the output bit at $r$ is
one exactly when $I_r=[B(r),r]\subseteq z$. Work on an output window
$[a,b]$. Input sites before $a$ are retained if needed.

### One pass maximizes the number of runs of ones

Select the first eligible interval in order of increasing right endpoint,
then repeat. Eligibility requires $I_r\subseteq U$. After an earlier
choice ending at $s$, also require a site $j$ with

$$
 s<j<B(r),\qquad j\notin L.
$$

This computes the maximum number of runs of ones.

To bound any output, take the first one of each run. Between successive
chosen output ones, a dark output requires a zero input. As the left and
right endpoints are ordered, such a zero cannot be inside either chosen
interval. It must be strictly between them. Thus the representatives
are feasible. An earlier feasible finish only makes the next gap easier
to find, so greedy obtains at least as many choices.

Conversely set all chosen intervals and $L$ to one, leaving all other
inputs zero. Each gap supplies an intervening output zero at the gap
site itself. The selected ones now lie in different runs. See
[IntervalPacking](IntervalPacking.lean) and [PackingSharp](PackingSharp.lean).

### Four passes maximize changes, including endpoints

At the left endpoint either pay 1 or force the **leftmost** site of
$I_a\setminus L$ to zero. At the right endpoint either pay 1 or force
the **rightmost** site of $I_b\setminus L$ to zero. Skip a forced choice
if its set is empty. Remove forced sites from $U$, run the pass above,
and score twice the number of choices minus the total paid.
Take the greatest score. Paying leaves an endpoint unrestricted.

To verify this, recall $V=2R-F(a)-F(b)$ for $R$ runs of ones. Each
forced endpoint is dark, so every score is attained or exceeded.
Conversely take any output. Pay for its bright endpoints. For a dark
left endpoint let $x$ be a zero in $I_a$. Forcing the leftmost available
site $j\le x$ to zero changes no bright output. Every interval in the
window containing $j$ already contains $x$, since it ends at or after
$a$. The right endpoint argument uses monotonicity of $B$. The two
forced choices can be made together, even when they coincide.
The proof includes one-site windows. See [EndpointChoice](EndpointChoice.lean)
and `four_exact` in [FourTests](FourTests.lean).

With prefix or streaming counts of forbidden sites and possible separators,
the four passes take linear time in the input span once $B,L,U$ are known.

## Computing the bound from the preceding row

Apply the [width-$w$ scan](ThinScan.lean) at $2ic_r+2r$. Use its
forced ones for $L$ and exclude its forced zeros from $U$. The times,
intervals and masks use the preceding row alone. The actual reading
$z$ satisfies these masks. For the four-pass maximum $K_w$ and the
old estimate $Q_w$ obtained by scanning the final sites separately,

$$
 V(F)\le K_w\le Q_w,\qquad K_{w+1}\le K_w .
$$

The middle inequality requires proof. An arbitrary filling need not
come from the game. For each such filling [IntervalModel](IntervalModel.lean)
defines all later outputs by conjunction, and proves the same update
for them. [ScanAfter](ScanAfter.lean) transports the scan certificates
through one update. [MaskDominance](MaskDominance.lean) inducts first
on time and then on site to prove that **every** resulting final word
obeys the old masks. Increasing width preserves all previous input pins.
The game statements are `scoreSharp` and `scoreUpper` in
[PackingGame](PackingGame.lean), plus `score_dominates` and
`score_wider` in [DominanceGame](DominanceGame.lean).

For example, it would suffice to show that for each sufficiently large
odd prime $p$ and every $m\ge1$ there is some $t\ge1$ with $k=p^{mt+1}$
and $10K_w<3(k-2)$ on the full row for some $w$. This follows from
`family_from_packing` with $M=3$ and $D=2$, as $(k-2)^2\ge k$ for
$k\ge5$. The conclusion would be infinitely many additions **any two**
of which together with 1 and 2 give a good four-element set. The
original question also requires subsets involving more than two additions.

## Reproduction

Run from the directory containing the sources, with assertions enabled.

```sh
c++ -O3 -std=c++17 linked_check.cpp -o linked_check
./linked_check 960 11 > links.txt
python3 summarize_links.py links.txt
python3 policy.py
```

The [C++ checker](linked_check.cpp) evaluates legal moves, including
deletions and ties. [The summary](summarize_links.py) reads the output.
Over $5\le k\le960$, there were 460,314 sites and 60,608,103 comparisons
of the interval identity at and after the cut. There were 45,823 final
intervals of length greater than one. The longest had length 127, at
$k=751$. All 5,729 occurrences of 101 met the singleton test.

| Width | Rows strictly improved out of 956 | Largest saving | New below 30% through 960 from | Old below 30% through 960 from |
|---|---:|---:|---:|---:|
| 1 | 905 | 190 | 959 | 959 |
| 3 | 879 | 172 | 933 | 959 |
| 5 | 847 | 156 | 580 | 951 |
| 11 | 718 | 122 | 35 | 45 |

The percentage uses $k-2$ edges. At $k=754$ and width 11 the bound
falls from 187 to 65. These are **finite measurements**. The independent
[Python check](policy.py) tests the optimization by exhaustive input
completion on 35,544 small interval and mask instances with 145,540
fillings. Each of the four endpoint choices can be uniquely optimal.

See [the axiom reports](links-axioms.txt) and
[replay instructions](README.md#verification-and-replay).
The analysis builds on [the paired-row work](paired-rows.md), including
Ho2ru's row and parity analysis and the unit-anchor triple law by
UlteriorAI, and on [the game definitions](../lean/BacherDefs.lean)
credited to Sudharsan Rajendiran.
See [the arithmetic background](quarter.md) for the number theory.
Work by gitfalconhub with Codex, independent agent review and earlier
exploratory discussion of public mathematics in the Antigravity app.
No claim of priority is made.
