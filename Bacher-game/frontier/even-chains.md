# Good sets from even scales in Bacher’s game

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753) choose any two positive piles and subtract the smaller from the larger. Equal piles produce a deletion. Temporary repetitions are allowed. A **P position** is a loss for the player to move. A **good set** has every nonempty finite subset P.

## The result for any fixed power

Choose any nonnegative integer $e$. For all sufficiently large even $x$, each of these two families works for **every** positive $c\le x^e$ and **every** positive common factor $b$.

$$
\{b,bx,4bx,8cbx\},\qquad \{b,bx,6bx,12cbx\}.
$$

Every one of the fifteen nonempty subsets is P. For example, choosing $e=10$ guarantees at least $x^{10}$ individual choices for the last element in each family once $x$ passes the threshold. The threshold depends on the exponent and can be very large. Separate choices need not be compatible with each other.

The Lean theorems [powerGood](ChainPowers.lean) and [sixPower](SixChain.lean) use only the standard axioms. The [higher-difference proof](every-power.md) explains why the exponent is arbitrary. For a five-element consequence and the limit of the method see [the five-pile test](five-pile-test.md).

This is partial progress on the [original question](https://lefttosolve.com/p/mo-401753). It does not provide an infinite good set or a seven-element example.

## Explicit ranges

For even $x>0$ the first family is good if **any** of the following holds.

$$
8c\le x+2,\qquad 192c\le x^2,\qquad 76800000c\le x^3.
$$

For example $x=48$, $c=12$, $b=1$ gives $\{1,48,192,4608\}$ at the quadratic boundary. The second family is good if $x\ge6708$ and $24c\le x$. These are sufficient bounds.

There are also exact outcome tests for four piles. The game $(1,x,kx,sx)$ has the same outcome as $(1,k,s)$ in each range below. Define $B(x)=\max(x+2,x^2/24,x^3/9600000)$.

| Middle ratio $k$ | Sufficient range | Exactly when the four piles are P |
| --- | --- | --- |
| $3$ | $7\le s\le B(x)$ | $s$ is odd |
| $4$ | $7\le s\le B(x)$ | $s\equiv 0$ or $2\pmod 8$ |
| $5$ | $x\ge6708$ and $11\le s\le x/2$ | $s$ is odd |

For every fixed $e$ and all sufficiently large even $x$, the respective upper limits on $s$ can all be replaced by $x^e$. The equivalences concern the **full position**. Row six here covers $s=12c$ and makes no general classification of the other columns.

## What the proof uses

We write $Q(x,y,z)$ for the assertion that $(1,x,y,z)$ is P. The Lean statements quantify over any set of positions satisfying the game recursion. The files [BacherDefs](../lean/BacherDefs.lean) and [MagnifyMoves](MagnifyMoves.lean) specify the game and the four-pile notation. The all-subsets theorem uses the actual predicate `Good`.

Write $A_i(t)=Q(x,ix,tx)$ and $H_i(t)=Q(x,ix,tx-1)$. A crucial difficulty is that the new pile of size 1 allows extra moves. Our earlier [scaling obstruction](new-directions.md) gives examples where the outcome changes.

* [ChainSubsets](ChainSubsets.lean) reduces goodness of **any** four-pile chain with positive even successive quotients to the full game. All pairs and triples in the chain are P. This uses the even-quotient pair rule, the three-pile argument and invariance under a common scale.
* [ChainActions](ChainActions.lean) reduces $A_i(t)$ for $1<i<t$ to four tests. Taking 1 from either of the smaller even piles can be answered by taking 1 from the other. A unique even maximum among otherwise odd piles is P. The remaining destinations are $A_{i-1}(t),A_i(t-1),A_i(t-i),H_i(t)$. When all four are N, the starting position is P.
* The lower rows supply $A_1(t)$ for odd $t\ge3$, the failure of $A_2(t)$ for those same odd columns, and $A_2(4r)$ for $r\ge1$. The tied maximum $A_3(3)$ is handled explicitly.
* [ChainFour](ChainFour.lean) proves the odd entries of row 3 by strong induction. For even predecessors 4 and 6 the winning replies reach $A_2(4)$ and $A_3(3)$. Later even predecessors can go to the preceding odd entry. At $A_4(8r)$, two of the replies use $A_3(8r-1)$. The third uses $A_4(8r-8)$ or, at the first step, deletion of a tied maximum. The remaining test in each row is the move to $H_i(t)$.
* [ChainLift](ChainLift.lean) proves $A_4(8r+2)$ with the same pattern starting from $A_4(2)=A_2(4)$. For $r>0$ the quotient of $(8r+2)x-1$ by $4x$ is even. This handles the extra move. The other columns have explicit moves to P. Evaluation of the smaller triples gives the stated equivalence.

## Blocking the top-minus-one opening

If $u,w$ are odd, $e$ is even, $u<e$ and $\lfloor w/e\rfloor$ is even, then $Q(u,e,w)$ holds. [ChainBand](ChainBand.lean) gives the induction for this part of Ho2ru’s Rule C. Reducing $x$ by one therefore makes an even quotient a certificate that $Q(x,e,w)$ fails when $e>x$.

[ChainSweep](ChainSweep.lean) propagates the certificate. Let $x=2a$, $k\ge 2$ and $d\ge k$ even. At each row $j=2,\dots,k$ use $w_j=(d+j)x-1$. Choose even starting points $p_j$ satisfying

$$
(j-1)x<p_j<jx,\qquad p_j+x\le p_{j+1},\qquad
\left\lfloor w_j/p_j\right\rfloor\text{ even}.
$$

The middle condition applies only when $j<k$. For each even $p_j<p\le jx$, the position $Q(x,p-1,w_j)$ is P. To see this, check the six moves.

1. Taking one from $x$ leaves only odds.
2. Taking one from $p-1$ gives the starting N position or one that can move to the preceding P position.
3. Taking one from $w_j$ or subtracting $p-1$ from $w_j$ can be answered by reducing $x$ by one. Here $2p\le w_j+1$ guarantees a unique even maximum after the response.
4. Subtracting $x$ from one of the two larger nonunit piles can be answered by subtracting $x$ from the other. The preceding row supplies the resulting P position. At $j=2$ the even-quotient rule supplies it directly.

At the right endpoint, $Q(x,kx,w_k)$ can therefore move to P. This argument rules out **one opening** from the original full position. The other five moves need the preceding game arguments. The propagation works for an arbitrary number of rows.

## Finding the starting points

For the linear and quadratic bounds there are two symbolic constructions and a finite supplement.

**Small columns.** In row 3, write $x=2a$. For odd $7\le s\le x+1$ other than 9, [ChainArithmetic](ChainArithmetic.lean) constructs $p_2,p_3$ with quotient values $s-3$ and $2\lfloor(s+3)/6\rfloor$. The inequality $p_2+x\le p_3$ is sufficient because propagation first uses the preceding row at $p_3+2$. At $s=9$ the quotient at the endpoint is already two. In row 4 at $s=8c\le x+2$, use the row 3 construction at $s-1$ and one final step starting at $4x-2$, with quotient $2c$. See [ChainUpper](ChainUpper.lean).

**Long columns.** Write $p_j=2q_j$, so the required parity test is

$$
\left\lfloor \frac{C}{q_j}\right\rfloor\equiv 0\pmod 2,
\qquad C=(d+j)a-1.
$$

Here is the arithmetic observation in [EvenWindow](EvenWindow.lean). For positive integers $u,n$, if

$$
6C\le u^3,\qquad (u+1)(u+1+n)(u+1+2n)\le Cn^2,
$$

then some integer $q$ between $u$ and $u+1+2n$ has even quotient. Indeed, suppose all the floors are odd. The real function $C/q$ has consecutive second differences between zero and $1/3$. Each second difference of the floors is an even integer strictly larger than $-2$, hence nonnegative. Two successive such differences $A,B$ satisfy $A+2B<4$. The coefficients are $(1,0,-3,2)$, so rounding increases the true sum by strictly less than three. Thus $B=0$. The final $2n+1$ floors lie on a line. Their midpoint second difference vanishes, yet the corresponding unrounded second difference is at least two and rounding cannot remove two. This is a contradiction.

[WindowFit](WindowFit.lean) places these intervals at

$$
n=\left\lfloor a/(2k)\right\rfloor,\qquad
u_j=(j-1)a+1+(j-2)(1+2n).
$$

The next interval starts exactly $a$ above the previous right endpoint. Combining this with the game argument gives a separate rule [highRule](ChainLong.lean) valid for **any** $k\ge2$. If $d\ge k$ is even,

$$
a\ge 2k(2k+1),\qquad k^3(2k+1)^2\le d,\qquad 6(d+k)\le a^2,
$$

then the move taking one from the largest of $1,2a,2ak,2a(d+k)$ cannot win. This theorem does not need a finite calculation.

**The remaining intervals.** For $k=3,4$ only the following pairs $(a,s)$ remain after putting $s=d+k$, imposing $2a+2<s$ and $6s\le a^2$, and discarding columns that require no test.

| Row | Columns needing a check | Pairs |
| --- | --- | ---: |
| 3 | Odd $7\le s<1326$ | 179,726 |
| 4 | Multiples of eight $8\le s<5188$ | 763,899 |

[ShortOffsets](ShortOffsets.lean) proposes successive denominators and checks each inequality, coupling condition and quotient parity directly. One finite evaluation covers both rows. No assumption that this search always succeeds is needed.

**Still larger columns.** For $k=3,4$ a second construction works up to $9600000s\le x^3$. It matters beyond the quadratic bound when $x>400000$. If $C/q$ varies too quickly for the second-difference argument above, use eight points spaced twelve apart. Their true second differences at $z$ are

$$
\frac{288C}{z(z+12)(z+24)}.
$$

[Majorant](Majorant.lean) finds a starting point where all six differences lie between $2b+1/4$ and $2b+1/3$ for the same natural number $b$. The bounds used for the window beginning at $u$ are $u\ge6000$, $u\le36n$, $u^3\le6C$ and $1200000C\le u^4$. [EightParity](EightParity.lean) applies the weighted second-difference argument after accounting for the even offset $2b$. All odd floors would force the last five rounded differences to be exactly $2b$. Their midpoint second difference over three steps would be $18b$, but the true difference is at least $18b+9/4$. This is impossible. See [CubicWindow](CubicWindow.lean), [CubicHigh](CubicHigh.lean) and [ChainCubic](ChainCubic.lean).

## The fifth and sixth rows

[RowsFiveSix](RowsFiveSix.lean) treats odd $s\ge11$ in row 5 and positive multiples of 12 in row 6. For $s\le a$ and $a\ge3354$, split at $d=s-k=252$.

* For $d<252$, [GridThirteen](GridThirteen.lean) checks the needed directions on a grid of size thirteen with kernel reduction. The exceptional columns 13, 15 and 25 in row 5 admit a direct reply with quotient 2, 2 and 4 respectively. [LiftGrid](LiftGrid.lean) rounds each successful grid value $q$ up to $\lceil qa/13\rceil$. The clearance $a\ge13s$ preserves the quotient and the spacing. In this short range $s\le257$.
* For $d\ge252$, [MiddleFit](MiddleFit.lean) reserves $\lfloor a/6\rfloor$ steps per row. At the left endpoint the quotient is at least 42 and at most $a$. If it is odd, the first denominator after that quotient block has quotient one less, still within the reserved interval.
* For $s>a$ in the fixed-power result, take $a$ large enough to apply [powerOpening](ChainPowers.lean) throughout the remaining range.

[SixChain](SixChain.lean) proves the odd columns of row 5 by induction. Among the even predecessors 6 can reach $A_1(5)$, and 8 and 10 can reach the fourth row. All later even predecessors can move to the preceding odd entry. At $A_6(12c)$ two replies use $A_5(12c-1)$. Another uses $A_6(12c-12)$ or the tied maximum at the first step. The opening just treated accounts for the final test.

## Verification and credit

The game formalization follows Sudharsan Rajendiran’s statement in [BacherDefs](../lean/BacherDefs.lean). [WordMoves](../next/WordMoves.lean) retains the move and outcome predicates. The anchored triple argument follows [UlteriorAI’s R1](https://github.com/lefttosolve2/open-math-agents/pull/157099). [Ho2ru’s board note 2625693](https://lefttosolve.com/api/desk/board?problem=mo-401753) proves the parity rules and the whole ratio-two family. That family allows any positive even scale. See also [Ho2ru’s note 2625764](https://lefttosolve.com/api/desk/board?problem=mo-401753), the [earlier paired rows](paired-rows.md), and [Yuanhongde Wang’s one-addition periodicity argument](https://mathoverflow.net/a/518491).

This record is by [gitfalconhub](https://github.com/gitfalconhub) using OpenAI Codex. The study builds on [the preceding public source](https://github.com/gitfalconhub/open-math-results/tree/f11abc825863208299bdf2df7a5701dc5aa4c3fb/Bacher-game/frontier). Independent AI searches and counterexample checks informed the investigation. No claim of priority, peer review or platform award is made.

* [The fixed-power theorems](every-power.md), the [large-scale cubic theorem](ChainCubic.lean), the linear statements in [ChainFour](ChainFour.lean) and [SixChain](SixChain.lean), and [the five-pile reduction](FiveChain.lean) use only the standard Lean axioms. See [the captured main reports](chain-axioms.txt). The thirteen-unit calculation uses kernel evaluation.
* [ChainComplete](ChainComplete.lean) gives the union of all three explicit ranges for rows three and four. It adds one compiler-backed finite check from [ShortOffsets](ShortOffsets.lean). Its [dependency reports](short-axioms.txt) are separate. [ChainRange](ChainRange.lean) explains how the same induction accepts any proved supply of top-pile replies.
* [The five-pile numerical example](five-pile-test.md) has its own finite certificate and [dependency reports](five-axioms.txt). Neither finite decision enters the fixed-power theorems.

Use [Lean 4.33.1 and the pinned Mathlib](../next/README.md#replay). The [build script](replay.sh) compiles each module with warnings as errors. Run it from the Mathlib project.

```sh
lake env sh /path/to/open-math-results/Bacher-game/frontier/replay.sh
```

For optional independent checks, from this directory run the following with assertions enabled.

```sh
c++ -std=c++17 -O3 chain_check.cpp -o chain-check
./chain-check | cmp - chain_check.txt
./chain-check 6 20 16 | cmp - chain_six.txt
c++ -std=c++17 -O3 chain_offsets.cpp -o chain-offsets
./chain-offsets | cmp - chain_offsets.txt
python3 -B five_check.py | cmp - five_check.txt
```

The [direct game checker](chain_check.cpp) tries every legal subtraction in a bounded table. Its [first test](chain_check.txt) visits 58,174,162 states and compares 4,880 four-pile positions with the corresponding three-pile positions and the residue rules. Of these, 4,022 fall outside the explicit range. The [second test](chain_six.txt) probes rows five and six at small scales. The five failures occur at $x=4$, $c=12$ through $16$, outside the theorem. Our [earlier fixed-core result](../ratio424/README.md) already implies failure for this scale at **every** $c>11$. It is a useful check on the order of the quantifiers. These program outputs are finite observations. The [offset checker](chain_offsets.cpp) independently tests all 943,625 parameter choices in the supplementary ranges by advancing the offset one unit at a time. See the [expected counts](chain_offsets.txt).
