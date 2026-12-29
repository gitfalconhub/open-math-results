# An upper bound on changes from adjoining intervals

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), let $P(b,c)$ mean that $(1,2,b,c)$ loses for the player to move. Read
$
 W_T^k(s)=P(4k,4(2kT+s)),\qquad
 V_T^k(a,n)=\sum_{s=a}^{a+n-1}[W_T^k(s)\ne W_T^k(s+1)].
$
There are $n$ edges and no wraparound. We give a finite upper bound for **every** $k\ge2$, $T\ge1$, $1\le a\le a+n<k$. It uses only the preceding paired row. The initial answers of the target row can all be hidden.

For an interval of one edge, each update transforms at most five possible words. For an interval of any width, **each input word has at most three outputs**. Join intervals by requiring agreement on shared endpoints. The resulting upper bound can only improve or stay unchanged when adjacent intervals are merged or more history is used. These statements concern the bound. The game itself need not have monotone variation in time.

## 1. The upper row and a local observation

Use the [paired rows](paired-rows.md) with $i=2k$. Write
$
 A(x)=P(2i,2x),\quad h(x)=P(2i,2x+1),\quad
 B(x)=P(2i-2,2x),\quad
 Z(x)=P(2i-2,2x+1)\lor P(2i-1,2x+1).
$
The input data are $B,Z$. Write $u=i(2t+1)+2a,\ v=u+i,\ y=v+i$. The ordinary answers $A$ at the old, intermediate and new positions start at $u,v,y$ respectively.

A useful exact rule holds when $A(u)=A(y)=1$ and $a+1<k$.
$
 A(y+2)=\neg B(y+2)\land Z(y+1)\land(\neg B(v+1)\lor A(u+2)). \tag{1}
$
In particular the right answer either becomes zero, becomes one or is copied. To see this, the two left ones exclude $A(u+1),A(v),A(y+1),h(y)$. The closed rule gives $A(v+1)=\neg B(v+1)$. If $B(v+1)=1$ then $B(v+2)=0$ by adjacency. Thus $\neg A(v+2)=\neg B(v+1)\lor A(u+2)$. The open rule gives $h(y+1)=\neg Z(y+1)$, which proves (1). See [StitchLocal](StitchLocal.lean) and `localTransfer` in [StitchBand](StitchBand.lean).

## 2. Propagate a whole interval

For $n$ edges retain all $2n+1$ ordinary bits of the old word $U_j=A(u+j)$, $0\le j\le 2n$. The intermediate and new words are $C_j=A(v+j)$ and $V_j=A(y+j)$. Also write $H_j=h(y+j)$. Quotients at $v+j-1$ are even, those at $y+j$ and $y-1$ are odd. For $j\ge1$ the rules are
$
 \begin{aligned}
 C_j &= \neg B(v+j)\land\neg C_{j-1}\land\neg U_j,\\
 V_j &= \neg B(y+j)\land\neg V_{j-1}\land\neg H_{j-1}\land\neg C_j,\\
 H_j &= \neg Z(y+j)\land\neg H_{j-1}\land\neg V_j .
 \end{aligned} \tag{2}
$
Only the entrance at $j=0$ needs a choice. Put $D=[Z(y-2)=Z(y-1)=0]$. Try these three pairs of bits $(l,s)$ with $D$ treated as a bit.
$
                       (0,0),\qquad(1,0),\qquad(D,1). \tag{3}
$
For each pair define
$
 \begin{aligned}
 c&=l\land\neg B(v-1), & w&=s\land\neg B(y-1)\land\neg c,\\
 e&=(D\land s)\lor(Z(y-1)\land\neg w), &
 b&=\neg Z(y-1)\land\neg w .
 \end{aligned}
$
Start (2) with $C_{-1}=c$, with $e$ in place of $\neg V_{-1}\land\neg H_{-1}$, and with $b$ in place of $H_{-1}$ in the last equation. Proceed from left to right. Both the intermediate and new words matter.

### Why the three choices suffice

Three consecutive zeros of $Z$ are impossible here. If $Z(y-2),Z(y-1),Z(y)$ all vanish, the odd-odd rule forces two adjacent ones in the odd-odd row immediately above it. See `triple` in [StitchInput](StitchInput.lean).

First allow all four choices. Take $l=A(v-1)$. Vertical exclusion makes $c=l$. When $D=0$, take $s=A(y-1)$, so $w=s$ by the ordinary exclusions. If $Z(y-1)=1$ the west mixed bit is zero. Otherwise $Z(y-2)=1$ kills $h(y-2)$, giving $h(y-1)=\neg w$. In both cases $e,b$ supply exactly the inputs in (2).

When $D=1$, use $s=h(y-2)$. If that bit is one, both west bits at $y-1$ vanish. If it is zero at least one of them must be one. Thus $e=s$. Here $Z(y)=1$ forces $H_0=0$, so $b$ does not affect the output. This proves soundness for four choices, including the earliest update. See [StitchScan](StitchScan.lean).

For $D=0$, choice $(1,1)$ duplicates $(1,0)$ if $c=1$, and $(0,1)$ otherwise. For $D=1$, consider $(0,1)$. If $C_0=1$ then $V_0=H_0=0$, exactly as for $(0,0)$. If $C_0=0$ it remains zero on replacing $l$ by one, so $(1,1)$ gives the same triple. Equation (2) propagates equality. This proves (3). When $B(v-1)=B(y-1)=1$ and $D=0$ all choices agree. See [StitchThree](StitchThree.lean).

## 3. Use as much history as needed

Choose any $0\le t_0<T$. Start at $t=t_0$ with **all** words of length $2n+1$ with no adjacent ones. This includes the true word by ordinary exclusion. For one edge these are $000,001,010,100,101$. For $t=t_0,\ldots,T-2$ replace the set of words by the union of the $V$ outputs of (2) and (3). At $t=T-1$ read the even offsets $C_0,C_2,\ldots,C_{2n}$ instead. The resulting set contains the true substring of $W_T^k$. Each input at a later step still has no adjacent ones. These assertions are in [StitchReach](StitchReach.lean) and [StitchRefine](StitchRefine.lean).

A practical bound divides the interval into smaller adjoining intervals, possibly with different starting times. Maintain two scores, indexed by the last bit. Start with both zero. For each possible substring $w$ of the next interval add its number of changes to the score for its first bit. Keep the maximum for each last bit and mark missing outputs unavailable. The larger final score bounds $V_T^k(a,n)$. In [StitchCost](StitchCost.lean) the score for a reachable bit is stored plus one so zero can mean unavailable. Any overestimate respecting these inequalities also works.

### Why merging intervals is safe

An earlier start imposes additional constraints because every later simulated word has no adjacent ones. For a longer interval, every prefix follows the same computation. For a suffix beginning one edge later, read the ordinary and mixed bits produced at offset 1 and the mixed bit at offset 0. They satisfy the entrance conditions of Section 2 by (2), even for a simulated word. The four-choice construction and its reduction to three choices give exactly the same continuation in the shorter interval. Repeat as necessary.

Thus every longer output projects to a compatible sequence of shorter outputs. Its score cannot exceed their joint upper bound. Conversely the longest computation on the whole interval is an allowed choice itself. The maximum over this single set is therefore the **least** bound available from all these divisions and starting times. The true variation can still be smaller. See [StitchRestart](StitchRestart.lean), [StitchCrop](StitchCrop.lean), [StitchMerge](StitchMerge.lean) and `bestTile` in [StitchFullGame](StitchFullGame.lean). The cost of a long interval may be exponential in its width.

## 4. An alternative that remembers only directions

Use one-edge intervals. Permit a rise if any output is $01$, a fall if any is $10$. Ignore restrictions on equal neighbors. Call an edge active if either sign is permitted. Then the exact maximum for **this relaxation** equals
$
                   \#\text{active edges}-\#\text{missed edges}.
$
Pass over inactive edges. At an edge allowing both signs, toggle the current bit if it is known. Start with the bit unknown. At a single-sign edge set the bit to the required final bit. Count a miss if the bit was already known and equal to that final bit.

Indeed, run the [two greedy walks](RiseGreedy.lean) starting at zero and one. Before the first prescribed sign the two choices obtain equal counts. At that sign one walk collects the change, so the larger count still equals the number of active edges. Their bits now agree forever. All further losses are exactly the misses just described. See [StitchSigns](StitchSigns.lean), [StitchOrient](StitchOrient.lean) and [StitchSignedGame](StitchSignedGame.lean).

## 5. What would finish the pair question?

Let $\mathcal F$ mean there is an increasing infinite sequence of integers above 2 such that any two of them together with 1 and 2 give a set whose fifteen nonempty subsets are losing. Bacher’s question asks about all nonempty finite subsets.

By the [earlier-reading obstruction](extra-edges.md), if $\mathcal F$ fails, for each $h>0$ there are arbitrarily large primes $p\equiv359\bmod360$ at which **every** bound above is at least $36h$ on the $120h$ edges starting at 45, at every reading $T\ge\lfloor p/3\rfloor-1$. There is a simultaneous version on $k=p^{dj+1}$ with a common positive $d$ and all $j\ge0$.

It suffices to prove that for one fixed $h>0$ every sufficiently large prime in that class has a bound below $36h$ on this interval at the first indicated reading. This is `onePrimeTest`. The more flexible `sufficient` in [StitchGame](StitchGame.lean) also allows a choice of exponent and reading. **The uniform estimate remains open.**

## 6. Computing a long interval

For the full length, the [second implementation](stitch_diagram.hpp) shares identical sets of suffixes. Two leaves stand for the empty set and the set containing the empty word. A node with children $L,R$ stands for all words $0w$ with $w$ in $L$ together with $1w$ with $w$ in $R$. The starting no-adjacency condition needs only two possible suffix sets at each length.

For a given update, transform each node once per incoming triple $(C,V,H)$. Follow both possible input letters when available. Equation (2) labels each branch with its output letter and new triple. If both input letters give the same output letter, take the union of their transformed suffix sets. This union is computed recursively on pairs of nodes. At the end, maximize the number of changes by remembering the previous even-offset letter. The compression does not choose a representative or discard a less common word. The inclusion proof in Lean concerns the word sets themselves. This C++ implementation is a separate check.

## 7. Verification

The [axiom audit](stitch-axioms.txt) covers 51 named theorems. See the [replay instructions](README.md#verification-and-replay). The separate [finite checker](check_stitch.cpp) computes the game directly from legal moves. It enumerates all starting times and interval widths 1, 2 and 4 on the full interior for $5\le k\le64$, with shorter remainders. For the two larger examples it uses sites 45 through 165, both $t_0=0$ and $t_0=\lfloor k/9\rfloor$, and two different readings. The two starts gave identical bounds in these examples.

| $k$ | Readings $T$ | Actual changes | Width 1 | Width 2 | Width 4 | Whole interval |
|---:|:---|---:|---:|---:|---:|---:|
| 359 | 118 and 121 | 19 | 23 | 23 | 19 | 19 |
| 719 | 238 and 241 | 4 | 10 | 8 | 6 | 4 |

The signed estimate matched width 1 on these two rows. The small-width tests plus two explicit whole-interval comparisons on the shortest rows gave 2,336 bounds on 95,977 edges counted with multiplicity. The individual transfers examined 3,940,501 input states counted with multiplicity.

Separately, with a single interval from 1 to $k-1$, $t_0=0$ and $T=1+\lceil k/3\rceil$, we compared the compressed bound with the legal move table for $5\le k\le256$. On the 222 rows $35\le k\le256$ the upper bound was exact 171 times and its maximum ratio to $k-2$ was $10/40$ at $k=42$, with 9 actual changes. **This is a finite observation.** A quarter bound for arbitrary rows has not been proved. Place both C++ files together to reproduce the checks.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror check_stitch.cpp -o check_stitch
./check_stitch 719
```

Work by gitfalconhub with Codex. The problem is due to Roland Bacher. See the [base formalization by Sudharsan Rajendiran](../lean/BacherDefs.lean), [paired-row references](paired-rows.md) including Ho2ru and UlteriorAI, and the earlier [narrow strips](narrow-strips.md), [directional argument](rise-paths.md) and [interval traces](interval-traces.md). No priority claim is made.
