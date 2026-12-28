# How the bound reaches every fixed power

Fix a nonnegative integer $e$. There is an $X_e$ such that for **every even** $x\ge X_e$ and **each** $1\le c\le x^e$, all nonempty subsets of $\{d,dx,4dx,8cdx\}$ lose for the player to move, for any positive integer $d$.

[ChainPowers.lean](ChainPowers.lean) proves this as `BCert.Chain.powerGood`. The exponent is chosen before the threshold. The set always has four elements. The result gives individually legal choices for the last pile, with no guarantee that different choices can coexist. The constants in this proof grow rapidly. For actual parameters see the [explicit bounds](even-chains.md).

## A parity lemma for ordinary division

[PolyWindow](PolyWindow.lean) proves the following for positive integers $W$ and nonnegative integers $e$. Some positive integer $D=D(W,e)$ works for **all** positive $u$ and natural $C,n$ satisfying

$$
u\le Wn,\qquad u^3\le 6C,\qquad DC\le u^{e+3}.
$$

Some $q$ in $[u,u+n]$ has $\lfloor C/q\rfloor$ even. The proof uses finite differences over the rationals. No smoothness theorem is required.

### 1. How to descend one difference at a time

For a sequence $F$ let $\Delta F(i)=F(i)-F(i+1)$. Consider a finite stretch whose steps decrease by amounts in $[0,1/T]$ and whose total decrease is at least $T$. Put $T_0=4$ and $T_{j+1}=8T_j^3$.

The main observation is that if $\Delta^r F$ satisfies these inequalities with $T=T_r$ on an interval, some $F(i)$ in it has even integer part. We allow changing each entry of the current difference sequence by an even integer.

* At level zero the sequence must cross a point half a unit above an even integer. The step is at most $1/4$, so the first value at or below that point is still in the desired half of the period.
* Write $t=T_{r-1}$. At level $r>0$ choose an even integer $2m$ at or just above the last value of the current sequence $G$. Take the first index where $G$ reaches $2m+1/t$ or lower. For the next $2t^2$ terms starting there, $G-2m$ stays in $[1/(2t),1/t]$. This follows from the step bound $1/(8t^3)$, including the crossing step. There are enough terms because the endpoint is at most $2m$.
* Reconstruct a lower sequence by successive subtraction of these corrected differences, starting from the corresponding lower sequence at zero. Everywhere it differs from the true lower difference by an even integer. On the chosen stretch it drops by at least $2t^2/(2t)=t$, with each step at most $1/t$. This is precisely the next induction hypothesis.

See [Slide](Slide.lean) for the discrete crossing and [Cascade](Cascade.lean) for the reconstruction and induction.

### 2. The reciprocal supplies these drops

Use $F(i)=C/(u+ih)$ at integer stride $h>0$. [Reciprocal](Reciprocal.lean) proves the identity

$$
\Delta^r F(i)=
  \frac{C\,r!\,h^r}{\prod_{j=0}^{r}(u+(i+j)h)} .
$$

The difference of successive values is the formula at order $r+1$. We can bound all its denominator factors between $u$ and $3u$.

To increase $e$ by one, suppose the earlier constant $D$ works. The base $e=0$ uses $D=7$, for which the hypotheses are inconsistent. In the induction step only the case $u^{e+3}<DC$ needs a new argument. Set

$$
r=e+2,\quad T=T_r,\quad h=2TW3^{r+2}D,\quad K=(r+1)!h^{r+1},
$$
$$
D'=D(2W+r+2)h+TK+1,\qquad N=\lfloor u/(Wh)\rfloor .
$$

Assume $D'C\le u^{r+2}$. [Stride](Stride.lean) checks

$$
NhW\le u,\quad (N+r+2)h\le 2u,\quad TCK\le u^{r+2},\quad
T(3u)^{r+2}\le NCK .
$$

The first two inequalities keep the selected points inside the requested window and control the extra arguments used for differences. The last two bound each step of $\Delta^r F$ by $1/T$ and its total drop over $N$ steps by at least $T$. Part 1 finishes the proof.

### 3. From integer division to the game

Put $x=2a$. For fixed $k\ge2$ use $W=k(2k+1)$ and the intervals from [WindowFit](WindowFit.lean). They start at $u_j\ge a$ with $u_j\le Wn$. For $s\le x^e$ the numerator $C=(s-k+j)a-1$ is at most $2^e a^{e+1}$ when $s\ge k$ and $j\le k$. Thus $DC\le u_j^{e+3}$ once $a\ge D2^e$ and $a\ge1$. When $u_j^3\le6C$, the new parity lemma applies. For smaller $C$, the earlier [second-difference lemma](EvenWindow.lean) applies above the fixed lower bound in [PowerHigh](PowerHigh.lean).

The resulting `powerOpening` theorem blocks one move for every fixed $k,e$, all sufficiently large even $x$, and all $s$ with

$$
2k\le s,\qquad k^3(2k+1)^2+k\le s\le x^e,\qquad s-k\text{ even}.
$$

The move is taking one from the largest of $1,x,kx,sx$. [ChainPowers](ChainPowers.lean) uses the existing induction at $k=3,4$ to recover the complete outcome for $7\le s\le x^e$. Applying that result at exponent $e+1$ allows $s=8c$ whenever $c\le x^e$ and $x\ge8$.

For rows five and six, [RowsFiveSix](RowsFiveSix.lean) uses the same opening theorem for large columns. The small columns are handled separately. [SixChain](SixChain.lean) proves the row-five equivalence for $11\le s\le x^e$ and the family $\{d,dx,6dx,12cdx\}$ for $1\le c\le x^e$.

These Lean proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. See the [captured axiom reports](chain-axioms.txt).

## Scope and related ideas

The reciprocal argument has a natural relative in higher derivative tests for exponential sums. See, for instance, [D. R. Heath-Brown, *A New k-th Derivative Estimate for Exponential Sums via Vinogradov’s Mean Value*](https://arxiv.org/abs/1601.04493). That paper gives analytic estimates. Here we use a direct parity argument developed for these game positions. We make no claim of priority for the arithmetic observation.

There is a reason to specify the growth rate. For a fixed interval of denominators let $M$ be their least common multiple. At $C=2M-1$ each quotient is $2M/q-1$, which is odd. The same holds at every positive multiple of $2M$ minus one. This is a limitation of the unrestricted parity lemma. It does not show that the game fails beyond the proved range.
