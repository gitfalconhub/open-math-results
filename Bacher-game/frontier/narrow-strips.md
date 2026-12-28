# Testing for few changes in a narrow strip

This is a partial result on [Roland Bacher's game](https://mathoverflow.net/questions/401753).
The [preceding-row bound](history.md) can read a long stretch of a
row to predict any single bit. Here the number of input columns per
quotient is bounded in advance. The proof tolerates arbitrary answers
at the places left undecided.

We also give a simpler test using the odd sites alone. Both tests
apply to the existence of infinitely many additions to 1 and 2 that
are good **in pairs**. All 15 nonempty subsets of each four-element set
must lose. Subsets with three or more additions are outside this result.

## Two sufficient tests

For a loss on the four heaps $1,2,x,y$ write $P(x,y)$. Set

$$
 E_i(j)=P(2i,2j),\quad
 Z_i(j)=P(2i,2j+1)\lor P(2i+1,2j+1).
$$

Use $k\ge5$, $i=2k$, $T=2(1+\lceil k/3\rceil)$ and
$X(t,r)=it+2r$. The word is $F_k(r)=E_i(X(T,r))$ on $1\le r<k$.
Both tests read only $E_{i-1},Z_{i-1}$.

Here is one concrete version of [the theorem](StripGame.lean).
Suppose that for **each sufficiently large odd prime** $p$ and
**each** positive integer $m$ we can choose some $t\ge1$ such that,
at $k=p^{mt+1}$, at least one of the following holds.

* **Changes.** On some interval of $n$ edges with $n^2\ge k$, the
  largest possible number of changes after filling the unknown bits
  of a prediction below is strictly less than $0.30n$. The budget
  may be chosen freely.
* **Odd sites.** In some interval of $2n$ sites with $(2n)^2\ge k$,
  more than 60% of its $n$ odd sites pass the test below using
  two columns per quotient.

Then the infinite pair family exists. The interval must lie inside
the word. Either test may be used at each selected row. The theorem
also works with any fixed interval exponent $D\ge2$, a change
threshold $M/(3M+1)$ and an odd-site threshold $(A+2)/(2A+2)$.
The displayed version uses $D=2,M=3,A=4$.
**The hypotheses for arbitrarily large primes are open.**

## How to predict a site

Write $N_j=E_{i-1}(j)$ and
$B_j=[\lfloor j/i\rfloor\text{ odd}]\land\neg Z_{i-1}(j)$.
For $j>2i$ put

$$
 R_j=N_j\lor(B_{j-1}\land\neg B_{j-2}),\qquad
 h_j=\begin{cases}2 & B_{j-1}\\1&\text{otherwise}.\end{cases}
$$

The [one-bit recurrence](WestGate.lean) is

$$
 E_i(j)=\neg\bigl(R_j\lor E_i(j-h_j)\lor E_i(j-i)\bigr).
$$

For a derivation let $H_j=P(2i,2j+1)$. The [ordinary rules](SecondRules.lean)
give $H_j=B_j\land\neg H_{j-1}\land\neg E_i(j)$ and
$E_i(j)=\neg(N_j\lor E_i(j-i)\lor E_i(j-1)\lor H_{j-1})$.
A closed gate at $j-1$ rules out $H_{j-1}$. A first open gate there
forces at least one of $E_i(j-1),H_{j-1}$ to be true. For two
consecutive open gates the one at $j-3$ must be closed, since
[three consecutive zeros of the preceding Z are impossible](Precursor.lean).
Thus $H_{j-2}=\neg E_i(j-2)$ and
$E_i(j-1)\lor H_{j-1}=E_i(j-2)$, as required.

Start with budget $w\ge0$ at the target column. At $j\le2i$ return
unknown. At larger $j$ return zero if $R_j$ is true. Otherwise
evaluate the lag $j-i$ with the same budget and the left predecessor
$j-h_j$ with budget decreased by $h_j$. An unaffordable left step
returns unknown. Either predecessor being one forces zero. Two zeros
force one. Return unknown in all remaining cases.

[ThinScan](ThinScan.lean) proves every fixed bit is correct.
[ReadStrip](ReadStrip.lean) proves a stronger statement. Any two
legal fields with identical preceding-row data on columns $x$ satisfying

$$
 x+s+ui=j,\qquad 0\le s\le w+2,\quad u\ge0,\quad x\ge2i-1
$$

give the same prediction at $j$. Only $w+3$ columns are read per
vertical shift, including at a boundary between quotients.
[StripBudget](StripBudget.lean) proves that increasing the budget
can only decrease the resulting upper bound on changes.

**Scoring the interval.** Complement every odd-indexed prediction
and erase every unknown. Count the changes $S$ among the retained
bits in order. The maximum number of changes before complementing
and erasing is exactly $n-S$ on the original $n$ edges. Indeed,
a gap between successive fixed sites can alternate on every edge
exactly when the transformed bits agree. Otherwise one change is
lost, and that is enough. The free ends can always alternate.
[PinParity](PinParity.lean) proves this formula for arbitrary masks,
including no fixed sites. This is a maximum over completions of
the mask, which can include words that never occur in the game.

## A two-column test for a one

At site $r$ look for an odd $t$ with $2\le t<T$ such that

$$
 Z_{i-1}(X(t,r)-2)=1,\qquad Z_{i-1}(X(t,r)-1)=0
$$

and $N_{X(s,r)-1}=1$ for every even $s$ with $t<s\le T$.
The first condition forces a zero at time $t$. Each subsequent
even time forces a one and the intervening odd times must be zero
by the lag exclusion. Hence the final answer is one.
[LastOdd](LastOdd.lean) proves this implication.

In fact [ExactYes](ExactYes.lean) shows that this criterion describes
**exactly** the ones certified by budget $w=1$ at even final times.
Budget zero can never certify a one. At an even sample, a budget-one
positive prediction requires the preceding $N$ to be one and the lag
to have a negative prediction. That $N$ rules out the north blocker
at the previous time by subtraction in row $i-1$. The negative
prediction must therefore come from the displayed $Z$ pair or a
positive prediction two steps earlier. This gives the equivalence
by induction.

## Why either test suffices

Failure of the pair family would give a finer reduced class of odd
indices without late partners. On that class a site with even
canonical inverse modulo $k$ is marked and must satisfy
$F_k(r)=[r\text{ even}]$. The [odd-gap argument](third.md) gives
the conditional lower bound $M n/(3M+1)$ for the change count on
every sufficiently long interval of the selected prime powers.

The digit translations used there are all even. Thus the mark
patterns can be counted separately on each parity. On an interval
of $2n$ sites take a set of at least $(4A+3)2n/(4A+4)$ eligible
starts in the [block count](BlockCount.lean). At most $n$ starts
have the other parity. This leaves at least $(2A+1)n/(2A+2)$
of the desired parity, and translation preserves it. The same
pattern estimate for each length-$L$ pattern now gives at least
$An/((A+1)2^L)$ occurrences with that starting parity.
The disjoint patterns 10 and 11 account for at least
$An/(2A+2)$ marked odd sites. All of them must be zero. At most
$(A+2)n/(2A+2)$ odd sites can pass the test for a one.

[ParitySites](ParitySites.lean), [ParityPatterns](ParityPatterns.lean)
and [OddPressure](OddPressure.lean) prove these bounds.
The prime threshold can be enlarged so both bounds hold together,
with the same finer class and exponent step as in the previous proof.
This contradicts either sufficient test. The exact statements
`jointClass` and `family_from_strips` are in [StripGame](StripGame.lean).

## Separate finite checks

The [direct checker](strip_check.cpp) uses the ordinary legal moves.
Before it evaluates the row for heap $4k$ it predicts the sampled
answers from the rows for heaps $4k-2,4k-1$. It computes the minimum
budget needed to prove each bit, saturating the costs above 11 at
12. It independently repeats the budget-one test using four columns
and compares every positive prediction with the two-column test.
The actual outcomes are then checked against both predictions.

The [window checker](strip_windows.py) searches for a qualifying
interval whose endpoints are fixed, using the exact score $n-S$.
It separately compares whole rows and checks odd-site windows
starting at odd indices. The latter use the smallest even number
of sites at least $\sqrt{k}$.

| Test | Range passing in the sample |
|---|---|
| Budget 1, some interval of at least $\sqrt{k}$ edges below 30% | 34 through 1760 |
| Budget 11, whole row below 30% | 45 through 1760 |
| Two columns, more than 60% of odd sites certified one in some tested window | 42 through 1760 |

At $k=111$ budget one permits 67 changes on all 109 edges, but only
three on the first 11 edges. At $k=220$ the best tested odd fraction
is $5/8$. The intervals can matter.

```sh
c++ -O3 -std=c++17 strip_check.cpp -o strip_check
./strip_check 1760 > strips.txt
python3 strip_windows.py strips.txt
```

The two prediction strings and game outcomes for all 1,756 rows
also agreed with a separate local implementation using paired
recurrences. The commands here reproduce the table using only
the direct checker. The ranges indicate finite observations only.

## Verification and credits

See the [axiom reports](strip-axioms.txt) and
[Lean replay instructions](README.md#verification-and-replay).
The formal theorems prove the recurrences, the upper estimate,
the conditional lower bounds and the two implications.
The finite data are outside the Lean proof. See also the
[game credits](earlier-rows.md) and the
[number-theoretic context](quarter.md). Work by gitfalconhub with
Codex and independent agent checks. No priority claim is made.
