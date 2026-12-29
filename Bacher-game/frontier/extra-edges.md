# Three tenths of the edges change at every reading from q−1 onward

For Roland Bacher’s [game](https://mathoverflow.net/questions/401753), write $P(b,c)$ when $(1,2,b,c)$ is losing for the player to move. Put
$$
 W_t^k(s)=P(4k,4(2kt+s)),\qquad q=\lfloor k/3\rfloor,\qquad
 u=W_{q-1}^k,\quad v=W_q^k,\quad F_k=W_{q+1}^k .
$$
A retained edge at $s$ has the same ordered unequal pair at sites $s,s+1$ for every $t\ge q-1$. A retained center at $s$ has the triple $010$ on $s-1,s,s+1$ for every such $t$. There is no wraparound edge.

Let $\mathcal F$ be the existence of a strictly increasing infinite sequence of integers above two such that adjoining any two of them to 1 and 2 makes all fifteen nonempty subsets losing. Bacher’s full question requires every nonempty finite subset.

## An interval at an earlier reading

Assume $\mathcal F$ fails. For every fixed $m\ge1$ there exists a positive $d$ such that, for arbitrarily large primes $p\equiv359\bmod360$, all $k=p^{dj+1}$ with $j\ge0$ satisfy two bounds on the $120m$ edges from site 45 to site $45+120m$.

* At least $34m$ edges retain the same oriented change at every $t\ge q-1$.
* At each such $t$, **at least $36m$ edges change**, a fraction of $3/10$. The additional changing edges may depend on the reading.

A reduced arithmetic progression of $k$ beyond a cutoff satisfies both bounds. The interval length is fixed before taking $k$ large.

Compared with [four fifteenths](six-rows.md), the retained-edge lower bound rises from 32 to 34 edges per 120, a fraction of $17/60$. A triple supplies two retained edges. The key additional possibility is a single retained edge outside a retained triple.

## A zero at a specified site

Use the [six-row progression](LeftSixLine.lean) up to endpoint $N$, so $k>3N+100$ and $k\equiv359\bmod360$. Its first two prescriptions give $F_k(s)=[s\text{ even}]$ from 2 to $N$, and $G(s)=F_{k-1}(2q+s)=[s\equiv2\bmod4]$ for even $s$ from 6 through $N$. The [nine-bit argument](nine-bits.md) gives $v=0$ at odd sites from 3 to $N$ and $v=1$ at multiples of four from 8 to $N$.

[LeftDark](LeftDark.lean) adds
$$
 19\le s\le N,\quad s\equiv3\bmod4
 \quad\Longrightarrow\quad W_t^k(s)=0 \quad(t\ge q-1).
$$
Here is the two-site rule behind it. For $k\ge12$, $3\nmid k$, $a\ge17$, $a+19\le k-2q-2$, the actual game gives
$$
 F_k(a+1)=0,\quad G(a)=1\quad\Longrightarrow\quad u(a+1)=0.
$$
Take $a=s-1$ for the stated zeros. Let $i=2k$, $x=2(q-1)i+2(a+1)$, $y=x+i$, $p=x+2i$, $w=x+3i$. For this paragraph use subscripts as offsets. At $b=i-A$ let $E_A(z)=P(2b,2z)$, $D_A(z)=P(2b+1,2z+1)$, $H_A(z)=P(2b,2z+1)$ and $Z_A=D_A\lor H_A$.

1. The [closed diagonal](PackPhases.lean) has $D_5=1$ at $y-5,y-3$. The next two closed rows force $D_4=1$ at $y-4,y-2$ and then $D_3=1$ at $y-3,y-1$. At $y-2$ the two diagonal blockers of $D_2$ vanish, so $Z_2=1$ and $H_1=0$. At $y-1$, $D_3=1$ forces $Z_2=0$. If $E_1(y)=1$, the neighbors $E_1(y-1),H_1(y-1)$ must vanish. The open gate at $y-1$ then forces $H_1(y-1)=1$. Thus $E_1(y)=0$.
2. $G(a)=H_2(w-4)=1$ gives $E_2(w-4)=0$. This settled bit complements its lag, giving $E_2(p-2)=1$. Therefore $E_1(p-2)=E_2(p-1)=0$. The gate at $p-2$ on offset 1 is closed and the lag $E_1(y)$ is zero, hence $E_1(p-1)=1$.
3. Consequently $E_1(p)=E_0(p-1)=0$. Also $H_0(p-1)=0$ by the closed gate. Since $v(a+1)\le F_k(a+1)=0$, the only remaining blocker of $E_0(p)$ is $E_0(y)$. This ordinary one forbids the lag $E_0(x)=u(a+1)$.

## Four local tests

The next four tests use the same six-row arithmetic. Write $J(s)$ for $u(s)=v(s)=1$. For each $r$ with $r+20\le N$ use the appropriate residue modulo 120.

| $r\bmod120$ | Forced conclusion | Retained edges, first period |
|---:|:---|:---|
| 47 | The last fill bit at $r-1$ vanishes, so $r-1$ is a retained center. | 45 and 46 |
| 75 | $J(r-1)$ or $J(r+7)$ or $u(r+5)=1$ | At least one of 74, 82, 79 |
| 103 | The center $r-1$ is retained. | 101 and 102 |
| 115 | $J(r-1)$ or $u(r+5)=1$ | At least one of 114, 119 |

For 47 use [Tracks.keep](PulseTriple.lean). For 75 and 115 the common one at $r-1$ gives a retained fall, since $r$ is a prescribed zero. Likewise $J(r+7)$ gives a retained fall at $r+7$. The third possibility gives a retained rise at $r+4$. Indeed $r+4$ is a prescribed zero and $v(r+5)=1$ because $r+5$ is divisible by four. The final alternating word supplies every later reading.

The surface used by [ExtraSurface](ExtraSurface.lean) has physical row $2k-A$ and column $(2q+1-t)2k+2(r-11)+z-24$ at $(A,t,z)$. For example the new and earlier readings at $r-1$ have $(A,t,z)=(0,1,44)$ and $(0,3,44)$. The same two readings at $r+7$ have $z=60$. [ExtraInputs](ExtraInputs.lean) and [AnchorGame](AnchorGame.lean) check every arithmetic requirement. [ExtraEdges](ExtraEdges.lean) converts the alternatives at 47, 75 and 115 to retained edges. The fourth case, at 103, supplies the zero endpoint for the next count.

## Why the two extra edges cannot collide

Consider the first block from site 45 to site 165. Translate every site by a multiple of 120 for subsequent blocks. Its possible centers are $46+4i$ for $0\le i<30$. The [earlier pair result](PulseTriple.lean) gives at least one retained center at any two consecutive indices. The new test gives index 0. The [earlier six-row theorem](LeftSixTwin.lean), used at $r=155$, gives both indices 26 and 27. In particular, the two centers at 150 and 154 belong to this block. The last 16 edges receive six changes from indices 26, 27 and one of 28, 29.

For the first 104 edges consider indices 0 through 25.

* If any of indices $7,9,17,19$ is retained, write it as $2j+1$. Keep this center and index 0. The intervening indices $1,\ldots,2j$ form $j$ pairs. The remaining indices through 25 form $12-j$ pairs. These give fourteen retained centers and 28 edges.
* Otherwise the pair rule forces centers at 70, 78, 110 and 118. The sixteen edges from 69 to 85 already have two edges from each of 70 and 78. The test at 75 adds at least one of 74, 82, 79. None is among 69, 70, 77, 78. Likewise the sixteen edges from 109 to 125 already have two each from 110 and 118. The test at 115 adds at least one of 114 and 119. The three remaining ranges start at 45, 85, 125 and each has 24 edges. The pair rule supplies at least six in each. Thus the count is at least $5+5+3\cdot6=28$.

This proves the count $28+6=34$. Every block uses only arithmetic inputs up to its right endpoint. Consecutive blocks share a site and no edges. See [ExtraBudget](ExtraBudget.lean) and [ExtraCount](ExtraCount.lean).

## From 34 retained edges to 36 actual changes

The retained centers 46, 102 and 150 give zeros at 45, 101 and 149 at **every** reading from $q-1$ onward. In any binary string with equal endpoints the number of changes is even.

From site 45 to 101, the first fourteen candidate centers have indices 0 through 13. The pair rule supplies fourteen retained edges. If index 7 or 9 is retained, the odd distance from 0 gives sixteen retained edges by the pairing above, now restricted to this shorter interval. Otherwise the credit at 75 adds an edge to the fourteen. Thus there are at least fifteen retained edges, and parity gives at least sixteen actual changes.

From 101 to 149, use indices 14 through 25. The initial center 102 and the test at 115 give at least thirteen retained edges by the same argument, using indices 17 and 19 for the two possible odd distances. Parity gives fourteen changes. The last sixteen edges still have at least six changes. This proves $16+14+6=36$ on the full block.

[AnchorBudget](AnchorBudget.lean) proves the pairing argument with an arbitrary even number of candidate centers, the parity lemma and the block count. [AnchorCount](AnchorCount.lean) sums the blocks and transfers the conclusion to prime powers.

The two counts are sharp for these **aggregate constraints alone**. For an abstract earlier word of period 120, put ones at sites congruent to $46+8j$ for $0\le j<15$, and at $154,80,81,120,121$ modulo 120. Give every later word ones at even sites only. This satisfies the prescribed zeros, retained centers, pair alternatives and edge credits. The counts are exactly 34 and 36. This example makes no claim about the full local recurrences or the actual game.

## Verification and attribution

The [axiom report](extra-axioms.txt) covers 36 checked results. The main Lean statements in namespace `BCert.Row12.Neighbors.Six.Extra` are `alignedProgression`, `alignedPrimes`, `Aligned.count`, `seventeenSixtieths`, `Aligned.actual`, `threeTenths` and `family_of_less_than_three_tenths`. The last theorem shows that $\mathcal F$ follows if, for some fixed $m$, every sufficiently large prime in this class has fewer than $36m$ changes at time $\lfloor p/3\rfloor-1$ on the indicated interval.

CaDiCaL found the local proof hints in the four files below. [FlowReplay](FlowReplay.lean) turns them into ordinary Lean proofs. The Lean build requires no external solver. See the [replay instructions](README.md#verification-and-replay). The independent [Python check](check_extra.py) uses [check_apart.py](check_apart.py) to reconstruct the local rules, replays the propagations, checks sample geometries and arithmetic signs, minimizes the abstract retained-edge count and checks the periodic example. Run `python3 check_extra.py` alongside the Lean files. The finite arithmetic tests do not establish the infinite progression.

| Local proof | Atoms | Premises | Derived clauses | Propagation reasons |
|:---|---:|---:|---:|---:|
| [47](Extra47.lean) | 554 | 581 | 297 | 1,174 |
| [75](Extra75.lean) | 1,481 | 1,573 | 941 | 3,566 |
| [103](Anchor103.lean) | 755 | 799 | 483 | 1,755 |
| [115](Extra115.lean) | 1,783 | 1,892 | 1,119 | 4,399 |

Developed by gitfalconhub with Codex. The [base definitions](../lean/BacherDefs.lean) credit Sudharsan Rajendiran. See [paired rows](paired-rows.md) for Ho2ru and UlteriorAI, and the [frontier notes](README.md) for earlier arithmetic and game results. The new argument uses [the six-label construction](six-rows.md), [the two-row prescription](nine-bits.md) and [retained changes](retained-changes.md). No priority claim is made. The two-addition family and Bacher’s full question remain open in this work.
