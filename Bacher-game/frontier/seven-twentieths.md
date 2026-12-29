# Seven twentieths on prescribed windows

Use [Bacher's game](https://mathoverflow.net/questions/401753) and the notation of [one-third.md](one-third.md). The two-addition family $\mathcal F$ asks for a strictly increasing infinite sequence above 2 such that adjoining any two sequence entries to 1 and 2 makes all fifteen nonempty subsets losing. Assume this family fails. Write $q=\lfloor k/3\rfloor$, $W_t(s)$ for the losing-position indicator at $(1,2,4k,4(2kt+s))$, and $u=W_{q-1}$. Write $V(a,b)$ for the number of changes at sites $a,\ldots,b-1$ in one reading $W_t$.

For every fixed $N$, there exists $d>0$ such that for arbitrarily large primes $p\equiv359\bmod360$, **all** $k=p^{dj+1}$ with $j\ge0$ exceed $N$ and satisfy both bounds at every $t\ge q-1$.

* If $a\equiv51\bmod120$ and $a+120m\le N$, then $V(a,a+120m)\ge42m$.
* For every $a+n\le N$, we have $7n\le20V(a,a+n)+316$.

The same primes work simultaneously for all indicated windows. The first bound gives the fraction $7/20$ without an additive loss on the aligned windows. The prefix length is fixed before choosing the progression. The argument counts actual changes at each reading. It does not require a common set of changing edges or give a density estimate on the entire row.

## Counting one block

Use [alignedPrimes](ExtraCount.lean) through $N+16$ so the final test may read sixteen sites beyond the counted block. Consider sites 51 through 171. Add the same multiple of 120 to every index in later blocks. Each interval of four edges ending at $e\equiv3\bmod4$ has zeros at both ends by [LeftDark](LeftDark.lean). Write $C_e=V(e-4,e)$. An occupied interval has a one in its interior and costs at least two. A double has interior $101$ and costs four. Consecutive intervals can be paired for at least two changes per pair by [PulseTriple](PulseTriple.lean).

**From 51 to 131 we get at least 26.** Use [the preceding argument](MoreBudget.lean) with two fewer pairs. From 51 to 99 the cost is at least fourteen. From 99 to 131, occupation at 103 and either 115 or 123 leaves three pairs and gives ten. If the first cost is below sixteen, the intervals ending at 91 and 99 are both blank. This forces occupation at 107 and either occupation at 111 or a double at 107. The four occupied intervals ending at 103, 107, 111 and either 115 or 123 leave two pairs. Alternatively 103 and 107 together cost six and leave three pairs. In both cases the second cost is at least twelve.

**From 131 to 155 we get at least ten.** The following three disjunctions are proved by finite propagation. In each row either $u$ has a one at a listed site or the indicated triple occurs.

| Local proof | One at a listed site | Or an interior $101$ |
|:---|:---|:---|
| [Reach143](Reach143.lean) | 142 | |
| [Reach135](Reach135.lean) | 134, 144, 146 | 140 to 142 |
| [Reach139](Reach139.lean) | 136, 138, 144, 145, 146, 152 | 132 to 134 |

[ReachInputs](ReachInputs.lean) obtains all signs from the same six-label prescription. The three surface starts are 131, 130 and 133. Coordinates are shifted by twenty when taking inputs from a surface ten sites earlier. [ReachRead](ReachRead.lean) translates the alternatives to costs. At every reading the intervals ending at 151 and 155 have retained centers at 150 and 154, respectively. In particular a one at 152 forces a double at 155. At readings after $q-1$, the ones at 140 and 144 already suffice for the following argument.

The intervals ending at 143, 151 and 155 cost at least six in total, and the pair ending at 135 and 139 adds at least two. Occupation at 147 or a double at 143 therefore gives ten. Otherwise the second row forces occupation at 135. The third row now forces occupation at 139, a double at 155 or a double at 135. Every alternative gives ten. [ReachBridge](ReachBridge.lean) checks this sum.

**From 155 to 171 we get at least six** by [Pay.fourSlots](PayFront.lean). Thus [ReachBudget](ReachBudget.lean) obtains $26+10+6=42$. The blocks concatenate along shared endpoints without repeating any edges.

## Arbitrary intervals and verification

First, for $n\ge119$ set $b=51+120\lfloor(a+68)/120\rfloor$. Then $a\le b\le a+119$. Keep all complete blocks from $b$ inside the interval. At most 119 edges at either end are discarded, giving the error $7\cdot238=1666$. For shorter intervals this preliminary estimate is immediate.

We improve 1666 to **316**. Let $D=7n-20V(a,a+n)$. This expression adds over intervals joined at a common endpoint. By [ReachTrim](ReachTrim.lean), $n\le4V+8$ for $a\ge21$. Indeed, move the left endpoint forward by at most three sites to a site congruent to 1 modulo 4, then take the longest segment of length $8m+6$ that fits. It gives $2(m+1)$ retained changes. Lengths at most eight are immediate. From any starting site the weaker $n\le4V+26$ holds, using the same estimate from site 21. These give $D\le2n+40$ and $D\le2n+130$, respectively.

* For the initial fragment ending at $b$, length less than 24 is covered by the first estimate. If $b\ge171$ and the length is at least 40, the last 40 edges give at least sixteen changes. The remaining prefix has at most 79 edges, so $D\le(2\cdot79+40)+(7\cdot40-20\cdot16)=158$. Otherwise the last 24 give at least ten. Either fewer than sixteen earlier edges remain or $b=51$ and at most 27 earlier edges remain. The latter allows even the weaker estimate.
* For the final fragment starting at a block boundary, use the first estimate below length 48. For lengths 48 to 79 the first 48 edges give at least fourteen. At lengths 80 to 119 the first 80 give at least 26. In each case apply the first estimate to the rest to obtain $D\le158$.
* An interval missing the first boundary altogether is shorter than 120. When $a<21$ its right endpoint is below 51. The elementary bounds above suffice in either case.

Thus [ReachUniform.allWindows](ReachUniform.lean) loses at most $158+158$ in the scaled inequality, including when the window begins at zero.

The main theorems in [ReachCount](ReachCount.lean), in the namespace BCert.Row12.Neighbors.Six.Extra, are sevenTwentiethsUniform and sevenTwentieths. The corollary family_of_third_plus shows that a bound $V(51,51+120m)\le40m+C$ at the earlier reading on all sufficiently large primes in this class would give $\mathcal F$. The threshold may depend on $m$ while $C$ must be fixed.

## How an upper estimate could finish the pair problem

[ReachTest](ReachTest.lean) links these conclusions to [upper certificates from the preceding row](overlap.md). For example, it suffices to bound **one** fixed block of 120 edges, from site 51 through site 171, by 41 changes at some reading $t\ge\lfloor p/3\rfloor-1$ for each sufficiently large prime $p\equiv359\bmod360$. This would contradict the first estimate at $j=0$. With flexible endpoints a bound $V\le n/3+C$ forces $n\le948+60C$ on the conditional rows. Hence `Stitch.fromPrevious` also permits a choice of interval for each sufficiently large such prime, inside a common fixed prefix, starting at a positive site and with length at least $949+60C$.

The primes 359 and 719 give the following counts from legal moves and independent bounds for a full 120-edge interval. These finite examples do not establish the required estimate for large primes.

| Prime | Readings | Actual changes | Upper estimate using the preceding row |
|---:|---|---:|---:|
| 359 | 118 and 121 | 18 | 20 |
| 719 | 238 and 241 | 3 | 4 |

To reproduce this table, take [check_stitch.cpp](check_stitch.cpp) and replace every `45,120` by `51,120` and `for(int a=45;a<165;` by `for(int a=51;a<171;` in a local copy. Compile as C++17 with optimizations and assertions enabled and run with argument `719`. Read the lines beginning with `large`. Both tested history depths gave the same estimates.

## Independent checks

CaDiCaL supplied proof hints. [FlowReplay](FlowReplay.lean) checks them in Lean without an external solver at build time. `python3 check_reach.py` independently replays the local implications using [check_apart.py](check_apart.py) and [check_extra.py](check_extra.py), tests arithmetic signs and sample geometries, and counts the three abstract minima. Finite tests supplement the Lean argument.

| Local proof | Atoms | Premises | Derived clauses | Propagation reasons |
|:---|---:|---:|---:|---:|
| Reach143 | 735 | 770 | 457 | 1,546 |
| Reach135 | 2,692 | 2,962 | 1,624 | 7,859 |
| Reach139 | 3,633 | 3,925 | 2,334 | 9,708 |

The finite model in [label-six-13-3.txt](label-six-13-3.txt) shows why extending the local input may help. Run `python3 check_label_six.py` to decompress the data and check its recurrences directly on 13 rows, seven time slices and 240 periodic columns. The counter includes 560 prescribed input signs. The first slice measured at time zero attains exactly $26+10+6=42$. The same model has 98 and 120 changes at times two and three. These are values in a truncated system with free boundary data. Extending this assignment to earlier times, further rows or a game position is unproved. The example establishes sharpness only for the explicitly tested local rules.

The four historical native checks in other modules are absent from the dependencies of these 60 theorems. See the [axiom report](reach-relay-axioms.txt) and run [replay.sh](replay.sh) for the Lean checks, including [the transfer between rows](cross-lag.md).

Developed by gitfalconhub with Codex. See [one-third.md](one-third.md) and [extra-edges.md](extra-edges.md) for dependencies and credits, including Sudharsan Rajendiran's [base definitions](../lean/BacherDefs.lean), Ho2ru and UlteriorAI. No priority claim is made. Both the two-addition family and Bacher's full question remain open in this work.
