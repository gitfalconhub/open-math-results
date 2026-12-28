# Why a failure is permanent in the ratio-four family

[Main statement](unlimited.md) · [Proof of the small tests](two-scales.md)

Write $Q(u,v,w)$ for a loss in $(1,u,v,w)$. Each displayed variable used as a pile is positive. Fix an even $x>0$ and put

$$
A_k(s)=Q(x,kx,sx),\qquad H_k(s)=Q(x,kx,sx-1).
$$

## Tools from earlier work

* A positive chain with three even successive ratios has all fourteen nonempty proper subsets P. The arguments for pairs and triples use the unit-anchor rule studied by UlteriorAI. The formal bridge is [ChainSubsets.chain_iff](ChainSubsets.lean). Scaling every entry by the same positive integer preserves all moves, as in [Scaling](../seven-obstruction/Scaling.lean).
* We use Ho2ru's ratio-two family and parity rules from [board note 2625693](https://lefttosolve.com/api/desk/board?problem=mo-401753), formalized in [ChainActions](ChainActions.lean) and [ChainBand](ChainBand.lean). In particular $A_2(4c)$ holds for $c>0$, and $A_2(s)$ fails for odd $s\ge3$. If $u,w$ are odd, $e$ is even, $u<e$, and $\lfloor w/e\rfloor$ is even, then $Q(u,e,w)$ holds. This last rule includes quotient zero. For even $x<e$ and odd $w$ at the same quotient, $Q(x,e,w)$ therefore fails by moving to $x-1$.
* When $1<x<y<z$ and $x,y,z$ are even, subtracting 1 from either smaller even pile can be answered by doing the same to the other. Only the four moves $z\mapsto z-1$, $y\mapsto y-x$, $z\mapsto z-x$, $z\mapsto z-y$ remain to check. This is [evenStep](ChainActions.lean).

## Third row

For odd $s$ equal to 1 or 3 modulo 6, $H_3(s)$ fails by the even quotient rule. Now $A_3(4)$ fails by moving to $A_2(4)$, and $A_3(6)$ fails by moving to the P position $A_3(3)$. To handle an even $s\ge8$, use the odd index $s-1$ unless it is 5 modulo 6, in which case use $s-3$. The chosen index $j$ is at least 7. It has $H_3(j)$ false and $A_2(j)$ false. Both $A_3(j-1)$ and $A_3(j-3)$ fail by induction, so $A_3(j)$ holds. This gives a legal winning move from the even column.

Consequently **all** even columns from 4 on fail. For each odd $s\ge7$, the same four moves now give $A_3(s)\iff\neg H_3(s)$. [TailThree](TailThree.lean) contains the induction.

One extra observation is essential. For every $c>0$ the odd positions

$$
Q(x,2x,w),\qquad (4c+2)x<w<(4c+3)x
$$

are P. At the left endpoint the position is N by moving to $A_2(4c)$. At any odd $w$ in this interval, $Q(x-1,x,w)$ and $Q(x-1,2x,w-2x)$ are P by the even quotient rule. They answer the moves decreasing $2x$ and those decreasing $x$ or subtracting $2x$ from $w$. The move subtracting $x$ from $w$ is answered by decreasing $x$ by one. Taking 1 from $w$ goes either to the left endpoint or to a position that can move to the preceding odd site. Thus the entire open strip is P.

In particular $A_3(s)$ holds for $s\ge7$ congruent to 3 modulo 4, by moving from $H_3(s)$ to the strip. Combined with the other two residue classes this leaves only odd $s\equiv5\pmod{12}$ outside this argument. See [TailStrip](TailStrip.lean).

## Fourth row

Let $4\mid s$ and $s\ge8$. The middle decrease reaches $A_3(s)$, which is N. The position $A_4(s-1)$ can move to $A_3(s-1)$, which is P since $s-1\equiv3\pmod4$. Thus

$$
A_4(s)\iff \neg H_4(s)\ \land\ \neg A_4(s-4).
$$

For $s=8c+4$, $c>0$, the quotient in $H_4(s)$ is $2c$, so $A_4(8c+4)$ is exactly the negation of $A_4(8c)$. Inserting this into the next application gives

$$
A_4(8(c+1))\iff \neg H_4(8(c+1))\ \land\ A_4(8c).
$$

For the start, $A_4(4)$ is N by deleting a repeated $4x$ and leaving the P triple $(1,x,4x)$. Iteration proves the [prefix test](TailFour.lean). The pairing of consecutive multiples of four is what makes an early failure permanent.

## A finite endpoint and an arbitrary-seed bound

[Yuanhongde Wang](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm/518491#518491) gave effective eventual periodicity by taking the finite closure of fixed piles. We use this idea, the fixed-pile recurrence also studied by Toolbloxindex, and the project's earlier [formal move extraction](../next/WordMoves.lean). The explicit bound below counts labelled slots, so it can greatly overestimate the number of distinct states.

For any fixed seed $b_1,\ldots,b_t$ of distinct positive integers at most $M$, retain every core obtained by independently decreasing each pile or deleting it. There are at most $B=\prod_j(b_j+1)$ such cores. Include the empty core. This collection is closed under moves. Knowing P or N for these cores with one added pile of sizes $n+1,\ldots,n+M$ determines every later column. At a later column, process cores by increasing sum. A move within the core reaches a smaller sum in that column, and a move on the added pile goes back at most $M$ columns. There are at most $2^{MB}$ records. Hence two agree among $2^{MB}+1$ consecutive records. This gives indices $i\ge0$ and $p>0$ with $i+p\le 2^{MB}$ such that for all $n>\max(i,M)$, the extensions by $n$ and $n+p$ have the same goodness. See [CoreBox](CoreBox.lean), [CoreHistory](CoreHistory.lean) and [CoreQuant.seedBound](CoreQuant.lean).

For the ratio-four test only the full game needs checking. A fixed 1 can be retained in every internal move since a tie with another 1 still leaves a 1. Thus $B=(x+1)(4x+1)$ suffices with $M=4x$. Sample records with stride $8x$ to get periodicity in $c$. The sequence on a periodic tail is constant by the prefix property. Its value at any one point in that tail decides whether every positive $c$ succeeds. See [TailTest](TailTest.lean).
