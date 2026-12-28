# A bound from the preceding row alone

[The change test](third.md) for Bacher's game asks about the number
of switches in a word of losing and winning outcomes. Here is a bound
that can be computed **before evaluating the target row**. It reads a
finite slice of one preceding row of paired columns. Every bit prior
to a chosen cutoff in the target row can be left unspecified.

## Input and theorem

Use $P(a,b)$ for a loss on the four heaps $1,2,a,b$ and write

$$
 E_i(j)=P(2i,2j),\quad H_i(j)=P(2i,2j+1),\quad
 D_i(j)=P(2i+1,2j+1),\quad Z_i=D_i\lor H_i.
$$

For $k\ge5$, put $i=2k$, $T=2(1+\lceil k/3\rceil)$ and
$F_k(r)=E_i(iT+2r)$. Take $a\ge1$ and $a+n<k$. For every integer
cutoff $b\ge1$ the procedure below gives a number $C_k(b,a,n)$
depending only on $E_{i-1},Z_{i-1}$ on $[b,iT+2(a+n)]$ and the indices.
Then

$$
 \boxed{V_k(a,n)\le C_k(b,a,n),}
$$

where $V_k(a,n)$ counts changes on the $n$ edges from $a$ through $a+n$.
An empty input slice is allowed. The estimate can be trivial when the
slice is too small.

## How to compute it

At columns $j>i$ put

$$
 P_j=E_{i-1}(j),\qquad
 B_j=[\lfloor j/i\rfloor\text{ odd}]\land\neg Z_{i-1}(j).
$$

Write $e_j=E_i(j)$ and $h_j=H_i(j)$. By the
[paired rules](SecondRules.lean) the two updates are

$$
 e_j=\neg P_j\land\neg e_{j-1}\land\neg e_{j-i}\land\neg h_{j-1},
 \qquad h_j=B_j\land\neg h_{j-1}\land\neg e_j .
$$

At each site keep the possible states $E,H,0$, where 0 means neither
answer holds. Start with all three possibilities for each column
$j<b$ or $j\le i$. For subsequent columns apply the updates to every
pair of possibilities at $j-1,j-i$, keeping the union of the resulting
states. Allowing combinations not realized by any one history can
only enlarge the set. At each sampled site $j=iT+2r$, record 1 if only
$E$ remains, 0 if $E$ was eliminated and a question mark otherwise.

The bound is the **maximum** number of changes in any completion of
these marks. For each permitted starting bit take the required answer
at a fixed site and switch at every free site. Keep the larger score.
For a proof compare another completion with the same starting bit.
At each step its number of changes so far, plus 1 if it currently
disagrees with the greedy completion, is at most the greedy score.
This follows immediately at a forced bit and by the toggle at a free
bit. [Completion](Completion.lean) proves the maximum is attained
among all completions of the recorded marks. No claim is made that
every completion is a possible game history.

## Why the prediction works

The [Lean implementation](CutRanks.lean) handles all cutoffs at once.
Each state carries a rank. A rank at least $b$ excludes that state
for cutoff $b$. Use zero ranks at $j\le i$, and write $w,x$ for the
rank triples at $j-1,j-i$. For example $w_0$ is the rank excluding the
state 0. Define

$$
 Y(x)=\min(x_H,x_0),\qquad
 R=\min(w_E,\max(w_0,\,[\neg P_j]x_E)).
$$

The new ranks, each capped above by $j$, are

$$
 r_E=\begin{cases}j&P_j\\\max(w_0,Y(x))&\text{otherwise},\end{cases}
 \quad r_H=\begin{cases}R&B_j\\j&\text{otherwise},\end{cases}
 \quad r_0=\min\left(w_H,\begin{cases}j&B_j\\R&\text{otherwise}.\end{cases}\right)
$$

To see the update, $E$ requires an empty west site and the absence of
$E$ at the lag. If the west site is not $H$ and $R\ge b$, it cannot
be $E$ either, and hence is empty. The exclusion of that empty state
is impossible. Thus $\neg P_j$ and $x_E\ge b$ must hold, forcing $E$
here. This proves the exclusion of $H$ when $R\ge b$. Once the west
$H$ is ruled out, either $B_j$ or the same argument rules out 0.

Induction makes all exclusions valid even for alternate histories
obeying the two equations only at $j\ge b,\ j>i$. A site with
$\max(r_E,Y(r))\ge b$ must have $e_j=[Y(r)\ge b]$. Every test at
cutoff $b$ depends only on earlier tests at that cutoff, which are
all false before $b$. This proves the [synchronization](CutHistory.lean)
and [finite input claim](ClockLocal.lean). The ordinary word is one
of the completions and hence satisfies the bound.

## Finite test

For the whole word use $a=1,n=k-2$. We evaluated both
$b_1=4k+1$ and $b_2=\max(4k+1,2k\lfloor k/4\rfloor)$ for all
$5\le k\le1760$. [The program](history_check.cpp) predicts before
evaluating the row for heap $4k$. It then enumerates the legal moves
on the relevant positions and checks each fixed bit. It also compares
the ranks at $b_2$ with a separate three-state transition table at
every column from $b_2$ onwards, through the last sampled site.
A two-score dynamic program maximizes the number of changes.

| Measurement | Result in this finite sample |
|---|---|
| Ordinary answers | 1,547,914 across 1,756 rows |
| Unresolved at $b_1$ | 177 overall, none from $k=68$ through 1760 |
| $C_k(b_1,1,k-2)/(k-2)<0.30$ | Every row from 45 through 1760 |
| $C_k(b_2,1,k-2)/(k-2)<0.30$ | Every row from 434 through 1760 |
| Largest second fraction from 434 through 1760 | $131/442$ at $k=444$ |

For instance at $k=444$ the second cutoff leaves 89 bits undecided.
Even the most variable completion has only 131 changes. The actual
word has 59. Earlier exceptions matter. At $k=44$ the first cutoff
allows 13 changes on 42 edges, though the actual word has only six.

All words agreed with the previous [direct-move run](twin_moves.cpp).
The programs share their game recurrence. The predictions are a separate
calculation and are checked against those game outcomes. The table is
computational evidence, separate from the general Lean inequality.

```sh
c++ -O3 -std=c++17 history_check.cpp -o history_check
./history_check 1760 > history.txt
python3 - <<'PY'
from fractions import Fraction
from pathlib import Path
rows = {}
for line in Path('history.txt').read_text().splitlines()[1:]:
    k, v, u, c, w, d, word = line.split()
    k, v, u, c, w, d = map(int, (k, v, u, c, w, d))
    assert len(word) == k-1 and set(word) <= {'0','1'}
    assert sum(x!=y for x,y in zip(word,word[1:])) == v <= c <= d
    rows[k] = v, u, c, w, d
assert list(rows) == list(range(5,1761))
assert sum(k-1 for k in rows) == 1547914
assert sum(r[1] for r in rows.values()) == 177
assert max(k for k,r in rows.items() if r[1]) == 67
for pos, last in [(2,44),(4,433)]:
    assert max(k for k,r in rows.items() if 10*r[pos]>=3*(k-2)) == last
assert max((Fraction(r[4],k-2),k) for k,r in rows.items() if k>=434) == (Fraction(131,442),444)
assert rows[444] == (59,0,59,89,131) and rows[44][:3] == (6,7,13)
print('Checked', len(rows), 'rows')
PY
```

## Verification and context

[SuffixGame](SuffixGame.lean) connects the prediction to the original
game. [ThirdGame](ThirdGame.lean) proves a sufficient test called
`family_from_thirty`. For each sufficiently large odd prime $p$ and
each positive integer $m$, it would suffice to find one $t\ge1$ and
one $b\ge1$ such that for $k=p^{mt+1}$,

$$
 10 C_k(b,1,k-2)<3(k-2).
$$

The conclusion would be infinitely many pairwise compatible additions
to 1 and 2. This hypothesis remains open. See the [axiom
report](history-axioms.txt), [replay instructions](README.md#verification-and-replay)
and [earlier credits](earlier-rows.md). Work by gitfalconhub with Codex
and independent agent checks.
