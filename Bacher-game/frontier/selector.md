# Bounding changes from the preceding row

This is a partial result on [Roland Bacher’s game](https://mathoverflow.net/questions/401753).
The question here is how often the answers to consecutive tests can
change. The proof gives a bound from **one earlier window and one binary
sequence read off the preceding row**. Only one extra change is allowed
for the two ends together, however far we go.

The binary sequence has the fewest changes possible under the two local
rules below when its first bit is fixed. These rules can still overcount
substantially. The bound does not yet prove the existence of infinitely
many pairwise compatible additions to $\{1,2\}$.

## How to use the estimate

Write $P(a,b)$ for the losing outcome on the four heaps $1,2,a,b$.
For row $i$ and column $j$ let

$$
 E_i(j)=P(2i,2j),\qquad H_i(j)=P(2i,2j+1),\qquad
 D_i(j)=P(2i+1,2j+1),\qquad Z_i=D_i\lor H_i.
$$

For any binary sequence $U$, let $V(U,b,n)$ count disagreements along
$b,b+2,\ldots,b+2n$. Thus $n$ counts edges. Use $i=2k$, $k\ge2$,
and write $Y=E_i$, $P_j=E_{i-1}(j)$. Define

$$
 B_j=[\lfloor j/i\rfloor\text{ odd}]\land\neg Z_{i-1}(j),
 \qquad S_j=B_{j-1},
 \qquad W_j=P_j\lor(S_j\land\neg(B_{j-2}\land P_{j-2})).
$$

For any $b\ge4k$ and $N\ge0$ the bound is

$$
 \boxed{V(Y,b-2k+2N,k)\le
 V(Y,b-2k,k)+V(W,b,N)+1.}
$$

The window moves by $2N$ physical columns. The formula works for
overlapping windows and across changes of quotient.

For the [ordinary observation](earlier-rows.md), take $k\ge5$,
$T=2(1+\lceil k/3\rceil)$, and $F_k(r)=E_{2k}(2kT+2r)$.
Start at any $a\ge1$ and use $n$ edges with $a+n<k$. Choose $b,N$
satisfying $b-2k+2N=2kT+2a$. For example $b=4k+2a$ and
$N=k(T-1)$ work. The left side includes every observed edge in
$[a,a+n]$. The two extra sites when $a=1,n=k-2$ are intentional.

## Why the estimate holds

Call an auxiliary binary sequence $w$ admissible if at each step
$j\to j+2$ it respects the following restrictions.

| Pair | Required condition |
|---|---|
| 00 | Both $P_{j+2}$ and $S_{j+2}$ are zero. |
| 11 | $P_{j+2}=1$ or both $S_{j+2}=1$ and $B_j=0$. |
| 01 or 10 | No condition. |

Three consecutive zeros of $Z_{i-1}$ are impossible in the range used
here. Each pair of zeros would force a one in $D_{i-2}$ at its right
end. Two consecutive ones contradict the move subtracting 2. This proves
that $W$ above is admissible. Indeed if $W_j=W_{j+2}=1$ while
$P_{j+2}=0$ and $B_j=1$, the formula forces $P_j=0$ and hence
$S_j=S_{j+2}=1$, giving the forbidden triple. The 00 rule follows
directly.

The formula also chooses a greedy path. Where 00 is allowed, the
new bit of $W$ is zero. Where 11 is allowed, it is one. For any
admissible $w$, induction on the number of edges gives

$$
 V(W,b,N)+[W_{b+2N}\ne w_{b+2N}]
 \le V(w,b,N)+[W_b\ne w_b].
$$

To see the induction step, if $w$ stays put then $W$ ends at the
same bit. If $w$ changes, it can pay for one change or one new
disagreement. Doing both would require them to disagree at the start.

Now let $X_j=Y_{j-i}$ and set
$\psi_j=Y_j\mathbin{\mathrm{xor}} X_j\mathbin{\mathrm{xor}}w_j$.
Write $\delta U=[U_j\ne U_{j+2}]$. The key inequality is

$$
 \delta Y+\psi_j\le \delta X+\delta w+\psi_{j+2}.
$$

If at least one input changes this follows just from parity. Otherwise,
when $Y$ changes, $X$ must be zero throughout by the subtraction of
$2i$. For a 00 step a one in $Y_j$ excludes $E_i(j+1)$ and the
condition excludes $H_i(j+1)$, so $Y_{j+2}$ must be one. For an 11
step $Y_{j+2}$ must be zero. In the mixed case $B_j=0$ excludes
$H_i(j)$ and $S_{j+2}=1$ forces either $E_i(j+1)$ or $H_i(j+1)$.
Thus a change always moves $\psi$ from zero to one when both inputs
are constant.

Summing leaves only the two endpoint values of $\psi$. Since $i=2k$,
the variation of the lagged sequence cancels all but two windows of
width $k$. Keeping the exact endpoint correction gives
$\psi_{b+2N}-\psi_b$ instead of $+1$.

## Two further ways to count

* [StrideLedger](StrideLedger.lean) keeps exact nonnegative losses for the
  uncombined inputs $X,P,S$. Merging $X$ and $P$ by OR cannot
  increase their total variation. After the merge an additional
  local difference is always zero or two.
* [GameVertical](GameVertical.lean) allows a separate starting time
  for each observed edge. For $A_t(r)=E_i(it+2r)$ let $J_t(r)$ mark
  two zeros in succession at $t-1,t$. Consecutive ones are impossible.
  A birth has $A_t(r)=J_t(r+1)=1$ and a loss has
  $J_t(r)=A_{t-1}(r+1)=1$. On each edge the change in disagreement is
  twice births minus twice losses, plus $J_t(r)-J_t(r+1)$.
  [Flux](Flux.lean) sums the identity. With nondecreasing starting
  times, [Vertical](Vertical.lean) bounds births by distinct rises
  of $E_{i-1}$ or drops of $Z_{i-1}$ at an odd time, including
  a possible shift to the edge just to the left. The initial and
  boundary terms are explicitly included in the definition of
  `vertical` in that file. This gives an independent
  sufficient test for the [pair question](frequency.md).

## Verification and limits

[GameSelector](GameSelector.lean) contains the ordinary game statement
`atCut` and its initial-cut specialization. The auxiliary
proofs are in [Precursor](Precursor.lean), [Routing](Routing.lean),
[BandSignals](BandSignals.lean), [ParityCost](ParityCost.lean),
[Selector](Selector.lean) and [Greedy](Greedy.lean). See the
[49 axiom reports](selector-axioms.txt) and
[replay instructions](README.md#verification-and-replay).

Run **python3 selector_check.py** for a separate small test.
[The script](selector_check.py) recursively evaluates all legal moves
without the row reductions and checks the minimum by a two-state
dynamic program for $5\le k\le18$. At $k=13$, $F_k=111111000000$ has
one change. The initial window has seven changes, the two separate
signals have twelve in total, and $W$ has ten. The bound with exact
endpoints is seventeen at that cut. This is a concrete limitation of
accumulating inputs that may later cancel. The finite check is
separate from the Lean proofs.

See [the earlier notes](variation.md) for the game reductions and
credits. This is AI-assisted work by gitfalconhub with Codex and
independent agent checks. No priority claim is made.
