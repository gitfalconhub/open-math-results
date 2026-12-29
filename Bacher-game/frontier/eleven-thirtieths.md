# Two short intervals and 44 changes per block

In [Roland Bacher's game](https://mathoverflow.net/questions/401753), let $\mathcal F$ denote a strictly increasing infinite sequence above 2 with the following property. Adjoining any two of its terms to 1 and 2 gives four piles for which every nonempty subset is losing. We use the existence of such a sequence as an intermediate goal. This leaves the larger arbitrary-subset problem open.

Write $P(b,c)$ for the losing indicator of $(1,2,b,c)$ and put

$$
W_t^k(s)=P(4k,4(2kt+s)), \quad
V(a,n)=\sum_{i=a}^{a+n-1}|W_t^k(i+1)-W_t^k(i)|.
$$

The second argument of $V$ in this note is an **edge count**. All comparisons use one reading at a time.

## The statements

Suppose $\mathcal F$ does not exist. For every fixed $N$ there is a positive $d$ and there are arbitrarily large primes $p\equiv359\bmod360$ such that every $k=p^{dj+1}$, $j\ge0$, exceeds $N$. At every $t\ge\lfloor k/3\rfloor-1$ the following hold.

* At $a\equiv51\bmod120$ with $a+40\le N$, **both** $V(a,20)\ge8$ and $V(a+20,20)\ge8$.
* At the same start residue with $a+120m\le N$, $V(a,120m)\ge44m$. This is $11/30$ of the edges.
* At any $a\ge0$ with $a+n\le N$, $11n\le30V(a,n)+430$.

[twoTwenties](BeyondShort.lean) and [allWindows44](BeyondUniform.lean) instantiate the same [alignedPrimes](ExtraCount.lean) construction. For simultaneous application use its prefix $N+136$, which covers the $N+56$ needed for the two short intervals. The claims concern prescribed finite prefixes. Taking $N=k$ after the prime is chosen is unjustified.

## A falsifiable upper-bound target

By [shortTest](BeyondShort.lean), it suffices for $\mathcal F$ to show that every sufficiently large prime in the residue class admits a [preceding-row upper certificate](overlap.md) for any **one** of these tests, at some allowed time.

| Sites, endpoints included | Edges | Sufficient upper bound |
|---|---:|---:|
| 51 to 71 | 20 | 7 |
| 71 to 91 | 20 | 7 |
| 51 to 91 | 40 | 15 |

The chosen test may depend on the prime. The theorem also allows translation by a multiple of 120 within a fixed prefix. For the displayed intervals take $N=91$. The lower bound uses $j=0$ here.

[Bounds for longer windows](BeyondTest.lean) allow up to $44m-1$ changes on the aligned $120m$ edges for one fixed positive $m$. An estimate $V\le n/3+C$ at an arbitrary offset would contradict $11n\le30V+430$ once $n\ge431+30C$. In `fromPrevious44` the interval can depend on the prime, must start at a positive site and must stay in one fixed prefix. The test `flexible44` allows a choice of exponent as well, with quantifiers specified in the file. **We have not proved the required eventual upper estimate.**

## Where the two extra changes come from

The [previous estimate](seven-twentieths.md) gave 42 per block. A truncated model with seven time slices meets that bound. We use one more earlier time and the same six arithmetic labels. Use $a=51$ in the local numbering and add the same multiple of 120 to all sites for subsequent blocks. Put $u=W^k_{\lfloor k/3\rfloor-1}$. The five new deductions are as follows.

| Kernel-checked deduction | At least one site where $u=1$ | Alternative interior pattern $101$ beginning at |
|---|---|---|
| [Beyond63](Beyond63.lean) | 62 | |
| [Beyond67](Beyond67.lean) | 56, 58, 64, 65, 66 | |
| [Beyond71](Beyond71.lean) | 56, 58, 68, 70 | 52, 60, 64 |
| [Beyond75](Beyond75.lean) | 74 | |
| [Beyond91](Beyond91.lean) | 82, 88, 90 | |

[BeyondInputs](BeyondInputs.lean) uses the surfaces starting at offsets $0,3,4,24,27$ from $a$. Moving a surface ten sites earlier and adding twenty to its coordinate gives the same physical entry. [BeyondRead](BeyondRead.lean) translates the alternatives to costs. For later readings the multiples of four give the needed occupancy directly.

Write $C_e=V(e-4,4)$ for $e\equiv3\bmod4$. Its endpoints are zeros. An occupied interval costs at least two changes, and an interior $101$ costs four. In each pair of successive intervals at least one is occupied.

1. On 51 to 71, the intervals ending at 55 and 63 are occupied. If 59 is occupied, the pair 67 and 71 supplies another two changes. Otherwise 67 is occupied by Beyond67. Beyond71 then gives occupation at 71 or a double at 55, 63 or 67. In every case the cost is at least eight.
2. On 71 to 91, the intervals ending at 75 and 79 are occupied by Beyond75 and [More79](More79.lean). At least one of 83 and 91 is occupied by Beyond91. If one is blank, 87 is occupied by pairing. The cost is again at least eight.
3. On 91 to 99, 99 to 131, 131 to 155 and 155 to 171 the previous estimates give $2,10,10,6$. The second uses the anchor at 103 and a bonus at 115. The last two are the [crossing](ReachBridge.lean) and [four-interval](PayFront.lean) estimates.

[BeyondBudget](BeyondBudget.lean) proves $8+8+2+10+10+6=44$ and concatenates blocks. The adjacent pieces share vertices only.

## Arbitrary endpoints

Let $D=11n-30V(a,n)$. Complete blocks have $D\le0$. From [ReachTrim](ReachTrim.lean), $n\le4V+8$ if $a\ge21$, and $n\le4V+26$ always. For example the first inequality gives $D\le7n/2+60$.

* For a fragment of fewer than 120 edges ending at an aligned site use a suffix of 72 edges with cost at least 26 when it fits. Otherwise use 40 with cost 16 if the endpoint is at least 171 and the length is at least 40. In remaining cases use the last 24 with cost ten if available. Apply the coarse estimate to the rest. At the first endpoint 51 there can be up to 27 initial edges needing the weaker estimate. These cases give $D\le250$.
* For a fragment beginning at an aligned site use the longest available prefix among lengths $104,80,40,20,0$, with respective costs at least $38,28,16,8,0$. The coarse estimate on the rest gives $D\le180$.
* If a window stops before reaching the first aligned site at or after its start, the coarse estimates suffice up to 105 edges. A start below 21 in this case forces the endpoint below 51. For longer windows still missing the boundary, extend left to the preceding aligned site. This adds at most 13 edges. Each added edge can decrease $D$ by at most 19, giving $D\le180+13\cdot19=427$ for the original.

See [BeyondTrim](BeyondTrim.lean) and [BeyondUniform](BeyondUniform.lean) for the arithmetic, including empty windows and clipping at zero.

## Reproduction and finite evidence

Run [replay.sh](replay.sh) for Lean and see the [30 theorem dependency reports](twenties-axioms.txt). CaDiCaL supplied the local hints. The Lean proofs use [FlowReplay](FlowReplay.lean) and the new theorem dependencies contain only the standard axioms. Run `python3 check_beyond.py` for an independent replay of the five local contradictions, arithmetic samples, abstract counts and endpoint losses. The five certificates use 1,930, 5,655, 9,451, 2,841 and 4,041 propagation reasons.

[check_twenty.cpp](check_twenty.cpp) adapts [check_stitch.cpp](check_stitch.cpp) using the same [decision diagram](stitch_diagram.hpp). Compile with `c++ -O3 -std=c++17 check_twenty.cpp -o check_twenty` and run `./check_twenty 719`. Lines beginning with `short` give the row parameter, time, test index (0, 1, 2 in the order above), legal-move count, full-history estimate, shorter-history estimate and peak diagram size.

We ran all $92\le k\le719$ at times $\lfloor k/3\rfloor-1$ and $1+\lceil k/3\rceil$. Among 1,256 readings, 36 had at least one twenty-edge count of eight or more. None had both. At $k=164,t=56$ the counts were 4 and 9. At $k=651,t=218$ they were 8 and 6. Neither fixed half passes the test on this larger class. The full-history estimate on all 40 edges never exceeded 14. Starting the transfer at $\lfloor k/9\rfloor$ instead lost all three tests on 12 readings.

| Prime | Times | Actual counts, left / right / combined | Full-history estimates |
|---:|---|---|---|
| 359 | 118 and 121 | 4 / 4 / 8 | 6 / 5 / 10 |
| 719 | 238 and 241 | 0 / 0 / 0 | 1 / 2 / 1 |

These are finite computations. Only two primes in the requested congruence class occur in that scan. The combined estimate can be lower than the sum of separate estimates because it enforces compatibility across the join.

Developed by gitfalconhub with Codex. See [Sudharsan Rajendiran's base definitions](../lean/BacherDefs.lean), the [paired-row references](paired-rows.md) including Ho2ru and UlteriorAI, and [the preceding bound](seven-twentieths.md) for the earlier dependencies. No priority claim is made. Both the pair-family question and Bacher's full problem remain open here.
