# At least one third of a prescribed interval at each reading

Use the notation of [the retained-edge estimate](extra-edges.md) for Bacher's [game](https://mathoverflow.net/questions/401753). Write $\mathcal F$ for the existence of an infinite strictly increasing sequence of integers above 2 such that any two of them together with 1 and 2 give a set whose fifteen nonempty subsets are losing. Set $q=\lfloor k/3\rfloor$ and let $W_t(s)$ be the losing-position indicator for $(1,2,4k,4(2kt+s))$. The earlier reading is $u=W_{q-1}$. A change at $s$ means $W_t(s)\ne W_t(s+1)$.

Assume $\neg\mathcal F$. For each fixed $m\ge1$ there is an integer $d>0$ such that there are arbitrarily large primes $p\equiv359\bmod360$ for which **all** $k=p^{dj+1}$ for $j\ge0$ satisfy
$$
  27+120m<k,\qquad
  \sum_{s=27}^{26+120m}[W_t(s)\ne W_t(s+1)]\ge40m \quad(t\ge q-1).
$$
The changing edges may vary with $t$. The interval begins at 27, which differs from the start 45 of the previous $36/120$ bound. The length is fixed before taking large primes. A reduced progression of sufficiently large $k$ also works by [alignedProgression](ExtraCount.lean). There is no edge joining the two ends.

## A first pair of implications

Use the [six-label progression](six-rows.md) through $N$, with $k>3N+100$. For $r\equiv43\bmod120$, $r+24\le N$,
$$
   \big(u(r-5)\land u(r-1)\big) \lor u(r+1)\lor u(r+5)\lor u(r+7).
$$
For $r\equiv55\bmod120$, $r+20\le N$, we get $u(r-1)=1$.

The two local implications are proved by finite propagation in [Pay43](Pay43.lean) and [Pay55](Pay55.lean). The first uses label indices $1$ through $6$, including two values at label 6. The second uses indices $1$ through $5$. [PayGame](PayGame.lean) verifies every input from the game using the common progression. For the first test the surface starts at $r-8$ and $r$ has surface coordinate $38$. Three entries at smaller coordinates use the surface starting at $r-17$ with the coordinate shifted by $18$. For the second test the surface starts at $r-12$ and $r$ has coordinate $46$. The time index $3$ on the top surface row is $u$.

Every later reading has a one at each multiple of four in this interval. In the first implication this gives the second alternative at $r+1$. In the second it gives a one at $r-3$, enough for the count.

## Count by intervals of four

Consider a block from $a$ to $a+120$ with $a\equiv27\bmod120$ and $a+120\le N$. We write the site numbers for $a=27$. Translate every number by $a-27$ in later blocks. All ranges include their two endpoint sites and charge only edges between those endpoints.

[LeftDark](LeftDark.lean) gives a zero every four sites starting at 27. Each four-edge interval between successive zeros contributes at least two changes if any interior bit is one. Any two consecutive such intervals contribute at least two in total because [PulseTriple](PulseTriple.lean) gives an isolated one at one of their two rightmost interior sites. More precisely each interval has a candidate center one step before its right zero. At least one of the two candidates has the triple $010$ at every reading.

* From 27 to 51, the retained centers at 30, 34 and 46 already occupy three intervals. If both 38 and 42 are positive, the six intervals pay at least ten. Otherwise the pair containing 38 and 42 pays two. A one at 44 makes the interval from 43 to 47 read $01010$ because 46 is retained. A one at 48 or 50 occupies the interval from 47 to 51. Either way the first implication gives ten.
* From 51 to 99, index the twelve intervals by $0,\ldots,11$. Interval 0 is occupied by the second implication or the later one at 52. The retained change at 74, 82 or 79 from [bonus75](ExtraEdges.lean) puts a one in interval 5 or 7. Both indices are odd, so the intervals between and after the two occupied ones can be paired. We get $2+2+5\cdot2=14$.
* From 99 to 147, the retained center at 102 occupies interval 0. The retained change at 114, 122 or 119 from [bonus115](ExtraEdges.lean) occupies interval 3 or 5. We again get fourteen.

So far every block gives $10+14+14=38$. Adjacent blocks agree at the shared zero and use disjoint edges. [PayBudget](PayBudget.lean), [PayFront](PayFront.lean) and [PayCount](PayCount.lean) formalize the count.

## The two bounds of fourteen cannot both be attained

Index a four-edge interval by its **right endpoint** $e$, so its sites run from $e-4$ through $e$. Call the interval occupied if a one occurs in its interior. Let $C_e$ be its number of changes. Occupancy gives $C_e\ge2$. The interior $101$ gives $C_e=4$. A blank interval has $C_e=0$.

Four more local implications hold. Each row of this table is a disjunction of the indicated possibilities for $u$. These coordinates use the same translation by $a-27$ as above.

| Local proof | At least one of these sites is positive | Or this triple is $101$ |
|:---|:---|:---|
| [79](More79.lean) | 76, 78 | |
| [87](More87.lean) | 74, 86 | 80 through 82 |
| [107](More107.lean) | 90, 96, 97, 98, 104 | |
| [111](More111.lean) | 90, 96, 97, 98, 108, 110 | 104 through 106 |

[MoreInputs](MoreInputs.lean) supplies the arithmetic signs at surface coordinates 46, 56, 58 and 52 for the respective endpoints. Some signs use a surface ten sites further left with the coordinate increased by twenty. [MoreRead](MoreRead.lean) translates each disjunction into an alternative about $C_e$. The same alternatives about $C_e$ hold at later readings because the sites 76, 72 and 96 are multiples of four.

Suppose the range from 51 to 99 costs less than sixteen. We first show $C_{87}\ge2$. A blank at 87 forces occupancy at 83 by pairing. The first row in the table gives occupancy at 79. The second row now gives either occupancy at 75 or $C_{83}=4$. In the first case the four occupied intervals ending at 55, 75, 79 and 83 leave only even stretches between and after them. Pairing those remaining eight intervals gives sixteen. In the second case the two intervals ending at 55 and 83 together cost at least six. Pairing the remaining ten intervals again gives sixteen.

Therefore 87 is occupied. The first eight intervals from 51 to 83 already give ten by the pair argument using 55 and either 75 or 83. In the last four, occupancy at either 91 or 99 along with 87 gives six by pairing. Hence $C_{91}=C_{99}=0$.

The third row now forces occupancy at 107. The fourth gives occupancy at 111 or a cost of four at 107. In the first case the four occupied intervals ending at 103, 107, 111 and either 115 or 123 leave the remaining eight intervals in pairs. In the second case 103 and 107 cost six and the remaining ten intervals can be paired. Both cases give sixteen from 99 to 147.

Thus the two ranges give at least thirty together, and the full block gives at least forty. [MoreBudget](MoreBudget.lean) formalizes the implication between the ranges. In [MoreCount](MoreCount.lean) the main statements in `BCert.Row12.Neighbors.Six.Extra` are `Aligned.tail30`, `Aligned.block40`, `Aligned.actual40`, `oneThird` and `family_of_less_than_one_third`. The last gives $\mathcal F$ if every sufficiently large prime of the indicated class has fewer than $40m$ earlier changes on this fixed interval for some $m$.

## An upper bound that would suffice

[ThirdTile](ThirdTile.lean) connects the result to the [preceding-row upper bound](overlap.md). Under the same failure hypothesis the signed count and **every** compatible subdivision must each allow at least $40m$ changes at those readings.

Take $m=1$. Consider the 121 sites from 27 to 147 and the reading $T=\lfloor p/3\rfloor-1$. Hide all initial bits and start the whole-interval computation at $t_0=0$. If the maximum from just the preceding paired row is at most **39** for every sufficiently large prime $p\equiv359\bmod360$, then $\mathcal F$ holds. The theorem `thirdTest` allows the more general choice of a fixed $m$, a selected prime power and a later reading.

Here are two finite checks at that interval. The numbers come from the legal-move table and the three-choice calculation. They do not give a uniform estimate.

| $p$ | $T$ | Actual changes | Signed bound | One-edge intervals | Whole interval |
|---:|---:|---:|---:|---:|---:|
| 359 | 118 | 16 | 19 | 18 | 16 |
| 719 | 238 | 7 | 12 | 12 | 8 |

To reproduce this comparison, take a copy of [check_stitch.cpp](check_stitch.cpp) beside [stitch_diagram.hpp](stitch_diagram.hpp). In the large examples replace every `45,120` by `27,120` and replace the direct-count loop `for(int a=45;a<165;++a)` by `for(int a=27;a<147;++a)`. Compile as in [the previous note](overlap.md#7-verification) and use argument `719`.

## Verification and attribution

The [axiom report](one-third-axioms.txt) covers 32 named theorems. See the [replay instructions](README.md#verification-and-replay).

CaDiCaL supplied local proof hints. [FlowReplay](FlowReplay.lean) converts these into Lean proofs and the Lean build needs no solver. Run `python3 check_third.py` beside the sources to independently replay the hints, test sample arithmetic coordinates and enumerate the abstract interval counts, including the joint minimum. The finite checks rely on [check_extra.py](check_extra.py) and [check_apart.py](check_apart.py). Their role is independent corroboration of the formal proof.

| Local proof | Atoms | Premises | Derived clauses | Propagation reasons |
|:---|---:|---:|---:|---:|
| [43](Pay43.lean) | 2,875 | 3,171 | 1,693 | 8,844 |
| [55](Pay55.lean) | 709 | 731 | 448 | 1,541 |
| [79](More79.lean) | 651 | 676 | 339 | 1,443 |
| [87](More87.lean) | 2,082 | 2,210 | 1,285 | 4,902 |
| [107](More107.lean) | 2,372 | 2,564 | 1,459 | 6,267 |
| [111](More111.lean) | 2,845 | 3,053 | 1,788 | 7,267 |

The numbers of label-6 inputs in these six certificates are 2, 0, 0, 1, 2 and 1 respectively. These counts describe the proofs used here. They do not establish logical necessity for the final bound.

Developed by gitfalconhub with Codex. See [extra-edges.md](extra-edges.md) for earlier work, notation and credits, including Sudharsan Rajendiran's [base definitions](../lean/BacherDefs.lean), Ho2ru and UlteriorAI. No priority claim is made. The two-addition family and Bacher's full question remain open in this work.
