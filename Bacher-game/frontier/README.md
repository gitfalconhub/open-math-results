# Restrictions and exact examples in Bacher’s game

[Roland Bacher](https://mathoverflow.net/questions/401753) asks for an infinite set of positive integers from which every nonempty finite subset loses for the player to move. We call such a set **good**, allowing finite sets too. A **P position** is a loss for the player about to move. At a move subtract the smaller of two piles from the larger, removing one copy when they are equal. Repeated piles are legal during play.

These are partial results. Some concern good sets, others concern just the necessary tests on pairs. None decides infinite existence.

## Extending a set from either end

**[Counting changes using equal and opposite answers](single-labels.md)** · A one-bit recurrence gives an upper bound from the preceding row. Prove the best count from disjoint conflicts and compare two calculations through row 1,760.

**[Two short tests and eleven thirtieths](eleven-thirtieths.md)** · Under the failure hypothesis, both 20-edge intervals from sites 51 and 71 require eight changes. Prove 44 per 120 edges and check upper estimates on 628 rows.

**[Seven twentieths on prescribed intervals](seven-twentieths.md)** · If the pair family fails, certain rows must change at least 42 times per 120 edges from site 51. Control the loss at arbitrary offsets and [compare changes in two rows](cross-lag.md).

**[One third from the earlier reading](one-third.md)** · If the pair family fails, some rows change at least 40 times per 120 edges from site 27. Prove this at every reading from the earlier time and connect it to both upper estimates.

**[Upper bounds from adjoining intervals](overlap.md)** · Hide the starting answers and propagate at most three outputs per input word. Longer histories and larger intervals refine the estimate. The proof covers every ordinary interval and every positive reading.

**[Three tenths at the earlier reading](extra-edges.md)** · If the infinite pair family fails, some rows have 34 retained changes per 120 edges and at least 36 changes at every reading from one step before the final updates.

**[Simultaneous variation constraints](classes.md)** · The no-family hypothesis restricts many rows at once. Count wrong marked answers, including shared factors, and derive a near-one-third rate per sampled edge along selected prime powers in almost all progression classes.

**[Two prescribed centers and a 4/15 bound](six-rows.md)** · If the pair family fails, selected prime powers retain at least 32 of every 120 edges in a prescribed stretch starting at 29. The earlier bound gave 30.

**[Counting changes in a chosen interval](interval-traces.md)** · A two-sided estimate and a certificate for individual edges. In a separate legal-move test the refined upper count is exact for every 5 ≤ k ≤ 960. The infinite case remains open.

**[Tracing each change through earlier readings](rise-paths.md)** · A signed count with no splitting or merging. One test needs only the preceding row. Another stays below one quarter of the available changes for every 35 ≤ k ≤ 960. Growth for unbounded rows is open.

**[Bounding changes from the mixed rows](open-intervals.md)** · An interval bound using a single earlier stretch of the mixed target row. Lean also verifies a case where the second preceding row is essential. The growth rate remains open.

**[When changes share an earlier position](shared-positions.md)** · Count overlaps across several rows exactly. A separate upper bound from one earlier stretch and the preceding row is below one quarter for 43 ≤ k ≤ 960. Its asymptotic rate remains open.

**[Counting changes along diagonals](diagonal-count.md)** · Bound the final variation from one earlier reading and the preceding row. The explicit test at time ⌈k/7⌉ passes for every k from 35 through 960. Its extension to unbounded rows remains open.

**[An interval with an earlier reading](moving-time.md)** · For k = 3q or 3q+1, every final answer from k−2q+4 to k−q−7 is already fixed at q−1. An older row can certify an even earlier reading. Includes Lean proofs and a direct test through k = 960.

**[One reading earlier on the last two thirds](suffix-copy.md)** · In rows k = 3q+1, the final change count on any interval from site q+2 onward exceeds the earlier count at q−1 by at most one. Includes a Lean proof and tests for the two-addition family.

**[Two changes that must stay in place](retained-changes.md)** · A Lean proof links the initial triangle to changes that must persist from the earlier reading q−1 under failure of the two-addition family.

**[A nine-bit test](nine-bits.md)** · Lean forces one of three earlier words on selected prime rows under failure of the two-addition family. A version for arbitrary widths gives six changes per eight edges.

**[A quarter test before the final update](quarter-test.md)** · Lean proves that failure of the two-addition family requires earlier variation approaching 25/99 on selected prime powers.

**[Four new starts in 18 sites](packing.md)** · Lean lowers the last-update allowance to a leading coefficient of 4/27 and gives a necessary 18 percent test on the earlier word.

**[Two earlier words bound the changes](fast-rates.md)** · A signed bound for every interval, an exact maximum under the run rules and a count of good fourth heaps.

**[Changes and good fourth heaps](five-marks.md)** · A finite guarantee, tests in the opposite direction and a bound on how far apart the required rows can be if the two-addition family fails.

**[Counting changes with different starting times](time-paths.md)** · Signed bounds using just the preceding row, a two-pass computation, and a proof for partitions. In a finite check the two-score test stays below 30% from 63 through 612.

**[Distinct positions for new drops](drop-keys.md)** · Two bounds on changes, a six-site exclusion at the second reading and three necessary losing positions. The numerical 30% threshold for large rows remains open.

**[Directed changes through all updates](directed-changes.md)** · Two signed bounds on every interval and a test using only rises and falls of projected words. A separate legal-move check covers rows through 416.

**[Two necessary changes on aligned rows](two-creations.md)** · Two disjoint triples must be created after the first reading if the pair target fails. A separate interval bound counts each source location at most twice.

**[Exact changes on the equal-heap boundary](equal-heaps.md)** · For heaps 1, 2, x, x there are exactly four changes per aligned eight steps from x = 8, with a sharp bound on every interval. The off-diagonal problem remains open.

**[The last update in every residue class](common-bound.md)** · For k ≥ 12 the final increase in variation is at most 4 + 2⌊k/12⌋. A stronger bound uses earlier rows. Variation before this update remains open.

**[An isolated drop and three earlier rows](isolated-drop.md)** · For multiples of three a failed test certifies no change. For k = 3q + 1 ≥ 16, Lean bounds the increase on every interval by 2 + 2⌊(k+2)/12⌋ and gives sharper bounds using earlier answers.

**[At most two extra changes when 3 divides k](opening-bound.md)** · For k ≥ 12, Lean bounds the final increase by disjoint 001 triples. When 3 divides k, the last step can fill at most one interval, so any window gains at most two changes.

**[An earlier guaranteed period](earlier-phase.md)** · Lean proves [agreement on the last 2⌊k/3⌋ answers](suffix-transfer.md) at an earlier reading. Across the full string, drops come from distinct edges of two explicit inputs. The limiting rate remains open.

**[Reading overlapping intervals](interval-bound.md)** · Lean proves the [locations of final drops](fixed-drops.md) persist in an earlier word and gives a sharper bound on changes. The four-pass test is exact for independent input fillings. The asymptotic rate remains open.

**[An earlier word bounds the changes](run-bound.md)** · Lean bounds the final number of changes by the number of runs on a cut chosen by earlier rows. A [five-bit test](five-bits.md) gives a separate obstruction. The 30% rate is a finite observation.

**[An exponential test on odd sites](rare-strings.md)** · Lean proves a sufficient condition using six ones at successive odd positions and [bounds changes using earlier rows](propagation.md). The large-prime hypothesis remains open.

**[Narrow strips and a two-column test](narrow-strips.md)** · Lean proves two sufficient tests for infinite pair compatibility. Both read a small part of the preceding row. Includes the direct legal-move comparison through row 1760.

**[A conditional lower bound approaching one third](third.md)** · If no infinite family of pairwise compatible additions exists, selected prime powers would require nearly one change in three in every sufficiently long interval. Lean checks the proof for any fixed target fraction below one third.

**[Predicting changes from the preceding row alone](history.md)** · A finite slice of an earlier row certifies an upper bound before the target row is evaluated. Includes a Lean proof and a separate direct check through row 1760.

**[Almost one quarter of the edges](quarter.md)** · The earlier one-in-22 test improves to any fixed fraction below one quarter. The Lean theorem is conditional on the failure of infinite pair compatibility.

**[Bounding changes from the preceding row](selector.md)** · Lean proves a bound using one earlier window and one binary sequence from the preceding row. It includes only one extra change for the endpoints, independent of the distance between windows.

**[How often Bacher’s answers would have to change](frequency.md)** · Lean proves a conditional lower bound of one change per 22 edges on long intervals in selected prime-power rows. Finding an interval below this threshold on suitable powers would suffice for the pair question.

**[One long constant stretch in Bacher’s game](prime-power-runs.md)** · Lean proves a sufficient condition on selected prime-power rows and a [local bound on the number of changes](window-cost.md). The required growth of constant stretches remains open.

**[Two opposite ends in Bacher’s game](twin-ends.md)** · Lean reduces an infinite pair-compatibility question to ruling out one pattern of five ordinary positions on certain progressions. The exclusion itself remains open.

**[Earlier repetition in Bacher’s game](earlier-rows.md)** · With heaps 1, 2, 72 and a varying fourth heap, the answers repeat every 144 starting at 982. The general proof also gives an exact formula for changes within a row. The frequency bound remains open.

**[Shared partners in Bacher’s game](partners.md)** · Six choices for the third number admit the same arbitrarily large prime partners. A general theorem reduces an infinite sequence of compatible pairs to arbitrarily long runs of finite tests. The infinite-set question remains open.

**[An unlimited last multiplier in Bacher’s game](unlimited.md)** · For each multiple of six from 12 through 144, the sets $\{d,dx,4dx,8cdx\}$ are good for every positive $c$ and $d$, with $x$ the chosen multiple. A sufficient test reduces the proof to two or three finite positions per scale. Each choice of $c$ gives a separate set. The infinite-set question remains open.

**[Good sets from even scales in Bacher’s game](even-chains.md)** · For each fixed power and all sufficiently large even scales, two four-element families allow every individual last multiplier up to that power. [Proof for every exponent](every-power.md) · [Why the fifth pile needs a separate test](five-pile-test.md)

**[Three tests for building larger Bacher sets](new-directions.md)** · A good triple that fails at every scale when 1 is added, a necessary condition for failure of the two-addition construction, and a period divisor for all scalings of the good pairs through 82.

The [scale criterion](magnify.md) and [progression theorem](progression.md), including its [alternating pattern test](strips.md), have proofs using only the standard axioms. The [rotation theorem](scaled-rotations.md) uses a general proof with the standard axioms and one additional native check for the finite list of pairs.

## When new residue classes appear

**[The first scale with infinitely many individual additions](scales.md).** For the triple 3, 4 and 24, doubling or tripling preserves the full catalog. Multiplying by four adds the entire progression 3, 1155, 2307, … . [StrideProof](StrideProof.lean) proves the finite calculation covers every index. [PhaseExact](PhaseExact.lean) and [PhaseCatalog](PhaseCatalog.lean) state the game results.

## All starting sets through 16

**[The first finite, nonempty lists of choices](sixteen.md).** Of the 116 nonempty good starting sets contained in 1–16, 106 have infinitely many individual additions and eight have none. The two remaining sets are 3, 12, 16 and 5, 12, 16. Each has two choices and the two cannot be combined. [SixteenAll](SixteenAll.lean) treats arbitrary starting sets in this interval. [TripleSupersets](TripleSupersets.lean) classifies the two exceptions without a bound on new elements.

## Exact choices for every starting set through 16

[Exact rules and least periods](patterns.md) cover every positive candidate for every starting set in the range. The [Python lookup](lookup16.py) reads [the table](patterns.txt) and supports a common scale. Three new finite checks use `native_decide`.

## Repeated scaled patterns

[The prime-power condition](copies.md) applies to any pattern with an indicated ratio and a bound on the number of copies in its good supersets. [CopyTest](CopyTest.lean) reduces the necessary separate tests at each fixed scale to a finite period.

## Two different obstacles to growth

[Sharp thresholds at 17, 65 and 83](pairs83.md) include the classification of every pair through 82, the first failures of a necessary divisibility test, and the smallest possible maximum of a starting set with exactly one addition. [PairHorizon](PairHorizon.lean) gives the main statements.

## Sharp periods for a family with no size bound

[RayBridge](RayBridge.lean) connects a test on 2a consecutive columns to actual additions to a good pair. The [proof and conditions](rays.md) include the sharp period for powers of two on the two specified residue classes and the full tail when the divisibility test fails.

## The factor of three in addition periods

[The proof](factor.md) applies [a Lean proof of Ho2ru’s progression lemma](LiftIndex.lean) to [all starting sets](LiftSeeds.lean). For the two specified residue classes it gives just [two possible values](RayFull.lean) for the least eventual period, and a single value when 3 does not divide the smaller pile.

## Ruling out a shorter period

[The full divisor theorem](full-period.md) gives a condition on one pile which forces the entire least common multiple of the doubled starting numbers to divide every period. [ThirdSet](ThirdSet.lean) proves it for arbitrary finite starting sets with infinitely many additions.

## All supersets of the anchor triple

**[Complete classification for 3, 4 and 24](joint.md).** The 70 individual additions give 92 pairs that work together. No three work at once. [The final theorems](JointFinal.lean) identify every good superset and every maximal one. [PackedSound](PackedSound.lean) proves the game checker sound without numerical assumptions. [JointPairTest](JointPairTest.lean), [JointTripleTest](JointTripleTest.lean) and [JointGraph](JointGraph.lean) use Lean’s native evaluator. The full pair check can run for many minutes.

## Seventy successes and a permanent obstruction

**[Exactly seventy individual additions](seventy.md).** For 3, 4 and 24 the smaller subset tests allow all multiples of 48. The full game fails from the seventy-first multiple onward. [The general proof for partial labels](PartialCycle.lean) allows undetermined positions in the periodic calculation. [The numerical certificates](SeventyCheck.lean) use Lean’s native evaluator.

## How scaling changes the answer

**[The optimal multiplier for 3k and 10k](sharp-grid.md).** Allow any new integer above the starting pair. The full third-heap test has period $1440k$ from $232k$ onward. No smaller multiplier works uniformly. Equality for the least period holds whenever 11 divides $k$. For [6 and 20](off-grid.md), the least period is 240 and it starts at 42.

**[The first blocked pair](least-pair.md).** The obstruction at 7 and 12 is due to yuka30240. Among good pairs with larger member at most 12 it is the only one admitting no larger multiple of that member. Each of the 37 other good pairs has a successful multiplier between 2 and 8. This is a two-heap starting set. The [obstruction at 72](first-block.md) is a separate question starting with 1 and 2 already fixed.

[An explicit cutoff](odd-bound.md) also bounds the start of the odd-anchor result below. All 69 axiom reports for these 24 new Lean modules use only the three standard axioms.

## Odd anchors and exact periods

**[For every odd $a$, start with $a$ and $3a+1$](odd-anchors.md).** The least eventual period for a third number is $2a(3a+1)$. All positive multiples of that period work, even the first one. For example 5 and 16 admit every positive multiple of 160 individually. An arbitrary good set containing this pair has only finitely many odd members. The theorem also applies under common scaling, with the fresh member on the same grid.

The [exact count](odd-family.md) covers arithmetic progressions of additions. [Three lists from the start](odd-good.md) give all additions to 3 paired with 4, 10 or 16. They use the entire seven-subset test.

For higher triples [a finite criterion](odd-three.md), [a paired-failure test](symmetric.md) and [a two-direction path argument](two-fronts.md) identify a remaining step. They do not give a uniform proof of parity for all second heaps. The 34 Lean modules in the odd-anchor update have 95 printed axiom reports, all within the three standard axioms.

## The infinite-set question

Two reductions apply to the original question, with every finite subset size included.

* **[Three forms of a possible solution](gcd-patterns.md).** It suffices to consider an even-quotient chain, a sequence of pairwise coprime odd numbers after common scaling, or a sequence with growing common factors and new pairwise coprime factors. The separation can exceed any bounds prescribed in advance.
* **[Keeping a prescribed finite seed](prescribed.md).** The question becomes one about [compatible remainders](limits.md) and tests with one extra heap. Each core can use different witnesses, even outside the set from which the solution will be chosen. Finding a suitable system and set remains open.

For [two simultaneous additions](two-new.md) to an arbitrary seed, a fixed choice of remainders leaves one evaluation per outer candidate. With 1 and 2 as seed, the [zero limit](JointTwelve.lean) leads to a divisibility question about the single position $(1,2,4p,8p(p+1))$.

For [a class of limits](finite-support.md), the first remaining tests start at four heaps. For pairs, [an arithmetic classification](profinite-pairs.md) covers arbitrary limits. Its first case is checked in Lean. Its other cases are written proofs with separate finite checks. A [pairwise P example with no infinite even-quotient subchain](pair-separation.md) is verified in Lean. The gcd and residue update added 31 Lean modules and 91 audited declarations, all using only the standard axioms.

[An exact period of 21,280](period-1419.md) for single additions to 14 and 19 illustrates how much the number of tests matters. The triple alone has least period 160. [The five interval cases](interval-seeds.md) explain precisely which anchors support the earlier interval argument.

## When adding a multiple stops working

With 1 and 2 already present, the lowest eligible third number with no successful larger multiple is **72**. Its full list of individual additions is periodic from 265 onward with least period 144. For example 96 and 120 work separately. Their pair fails, so they cannot occur together. [Exact list and proof](first-block.md) · [Shorter thresholds for all four-pile rows starting with 1 and 2](paired-rows.md)

Two further results show how a few known numbers constrain an otherwise arbitrary set.

* Given $4d$ in the set, all sufficiently large $n$ with $dn$ in the set share one remainder modulo 8. [Proof](anchor-four.md)
* Given $da$ and $db$ in the set with $a$ even and $b$ one away from a multiple of $a$, two later normalized members cannot differ by $b$ modulo $2a$ once both reach $b(3a+b)$. [Forbidden differences](forbidden-differences.md) · [Three possible lists at 6](six-classes.md) · [The triple period](even-rays.md) · [Two additional classes](middle-classes.md)

## What applies to every finite seed

* [Uniform periods](dilations.md) give one threshold and period formula for a finite seed under every positive scaling, including additions outside the scaled multiples. One finite window per scale decides whether arbitrarily large individual additions exist. The constants can be very large.
* [Prescribed pair outcomes](pair-universality.md) show a limitation of trying to rule out all infinite sets with pair tests alone. When infinitely many additions succeed individually, one can choose an increasing sequence of them with any prescribed pattern of wins and losses between its pairs. For additions divisible by twice every old number, the pair also determines all triples with one old number. [Mixed triples](mixed-triples.md) · [Exact tests left for two additions](remaining-tests.md)
* [Sharp period bounds](period-families.md) give the smallest common multipliers 4, 8 and 192 for fresh additions to pairs $p,ep$ with $e=2,4,6$ respectively. At $e=6$ the least period is 144 for [3 and 18](../triple36/README.md), and 1,152 for [6 and 36](SixOptimal.lean).

## What a single member can force

**If a good set contains 2, all sufficiently large members are multiples of 4.** More generally, fix any member $a$. Then for every sufficiently large member $x$,

$$
 a\mid 2x\quad\Longleftrightarrow\quad 2a\mid x.
$$

The threshold can depend on the set and on $a$. For instance, with $a=6$, this says that eventually every member divisible by 3 must be divisible by 12. It says nothing about members coprime to 3. See [Rigidity.lean](Rigidity.lean), theorems `BCert.Two.anchor`, `rigidity` and `obstruction`.

Here is the mechanism. If the set contains 2 and an odd number $b$, the forced pair game requires $b\equiv1\pmod4$. For every odd $b$ and $n\ge2(b+1)^2$, we prove the following rule for the **position** $(2,b,n)$.

| Class of $b$ modulo 4 | Values of $n$ giving P |
|---|---|
| 1 | 0 modulo 4 |
| 3 | 3 modulo 4 |

Thus beyond that explicit bound the triple test forces divisibility by 4. If there is no odd member, the pair with 2 already suffices. To handle an even anchor $a=2d$, keep only the multiples of $d$ and divide by $d$. For an odd anchor, the forced pair rule suffices.

The [row argument](TwoRow.lean) explains why the table stabilizes. Write $F_b(n)$ for the P indicator of $(2,b,n)$. For $n>b>2$ it is one precisely when all of $F_{b-2}(n),F_b(n-2),F_b(n-b)$ are zero. The row for $b=1$ follows from the [known anchored triple rule](../triple-classification.md). Assume the previous odd row is settled from $m$ on. Its winning residue for the second player is now forbidden. Of the three remaining residues, let $c$ be the predicted P class above. For $t\equiv c+2\pmod4$ and $t\ge m+3b$ the recurrence gives

$$
 F_b(t)=1\quad\Longrightarrow\quad F_b(t-4)=1\quad\text{and}\quad F_b(t-2b-2)=0.
$$

For $t\ge m+5b+2$ this is impossible. Iterating the first conclusion $(b+1)/2$ times reaches the forbidden value in the second. The remaining classes follow by substitution by $m+6b+4$. Taking $m=2(b-1)^2$ closes the induction.

## What changes at 4

**273 is the least odd $b$ such that $\{4,b\}$ has arbitrarily large odd individual additions.** Every odd $b<273$ fails for every odd $x\ge12273$. For $b=273$, every $13649+2184k$ with $k\ge0$ works. The progression includes infinitely many primes by Dirichlet’s theorem. See [FourQuery](FourQuery.lean) and [FourPrime](FourPrime.lean).

In fact for $x\ge12273$, the set $\{4,273,x\}$ is good exactly when $x\equiv1\pmod8$ and the pair $(273,x)$ is P. Exactly 136 of the 2,184 offsets in each successive block beginning at 12,273 work, giving density $17/273$ among all integers. [Exact criterion and block count](FourExact.lean)

The additions need not work with each other. The first two displayed choices 13,649 and 15,833 form a winning pair for the first player. In that progression the pair starting at index $k$ with its successor is P exactly when $k$ is odd. [Adjacency proof](Adjacency.lean)

The [finite certificate](FourData.lean) contains 144 periodic rows and 1,216 additional finite rows. [FourCheck](FourCheck.lean) checks the table against the [game recurrence](../next/VerifyBook.lean). For exclusions, a failed seed or a failed subset whose test repeats every eight columns suffices. For the positive result, all four subsets involving the new number repeat every 2,184 columns, a common period. The checks and the induction establishing their scope both appear in the Lean files.

## Exact periods for every seed of a given type

* **Pair tests only.** For a finite nonempty positive seed $A$, the test that $x$ forms a P pair with every $a\in A$ has least eventual period $2\operatorname{lcm}(A)$. It works from $x=1$. An elementary reflection gives minimality. Opposite residues modulo $2a$ can both pass only in residue zero. Start at a large common multiple of all $2a$ and step along any proposed period. Its first step and its $(2a-1)$st step are opposite modulo $2a$. See [Reflect](Reflect.lean), `PairWindow.period_iff`. The Lean statement also handles the empty seed using the empty least common multiple 1.
* **Full tests for a doubled pair.** For every $p>0$, fresh individual additions to $\{p,2p\}$ repeat from $x=1$ with least eventual period $4p$. Even the triple itself obeys a simple recursion. For $z>0$, $(p,2p,z+2p)$ is P exactly when $(p,z)$ is P and $(p,2p,z)$ is not. Iterating twice and imposing the pair tests gives the period. The successful addition $4p$ and the reflection argument give minimality. See [the proof](doubled-period.md) and [DoublePeriod](DoublePeriod.lean), `BCert.DoublePeriod.triple_shift`, `pure_period` and `period_iff`.

For the full game an additional sufficient condition works for any finite seed. If at some point in the periodic region one successful addition is divisible by $2a$ for every member $a$ of the seed, the least pair period divides that full-game period. In particular this holds for every period if such successful common multiples are unbounded. This follows by applying the same reflection argument to the progression starting at that point. [FullPeriod](FullPeriod.lean) proves it directly from the all-subset predicate.

## How many multiplied pairs can coexist?

Fix an integer $r>1$. Count odd starts $u$ for which both $u$ and $ru$ are in the set.

* The old [bound of two at $r=2$](../next/Doubles.lean) is sharp even for the full game. **All 15 nonempty subsets of 19, 38, 73, 146 are P.** A [strategy with 2,056 certified positions](sharp-double.md) proves this using only Lean’s standard axioms. Scaling gives sharpness at every fixed positive scale. Among two doubled pairs with odd starts $p<q$, the [least possible smaller start](least-start.md) is 17, attained with 79. The [least possible larger start](upper-start.md) is 73, attained only with 19.
* For the pair tests alone, infinitely many odd starts are possible **exactly when $r$ is even and at least 6**. See [OddRatio](OddRatio.lean), `PairWindow.odd_start_iff`. The finite cases $r=2,4$ have maxima 2 and 4 for the pair tests. An odd $r$ fails within each pair.
* Requiring starts coprime to $2r$ changes the answer at 6 and 12. The sharp pair-only maxima there become 4 and 8. The [proof for prime starts](prime-blocks.md) gives an exact criterion for prescribing any sequence of residue classes and links to the Lean sources.

The two exceptional constructions use increasing numbers $u_i>24$ congruent to 1 modulo 24 and starts $9^i u_i$. Take $e=6$ for $r=6$ and $e=8$ for $r=12$. The [Chinese remainder construction](DiagonalCRT.lean) imposes $e9^{j-i}u_j\equiv1\pmod{u_i}$ whenever $i<j$. This is possible successively since each new $u_j$ is coprime to all previous ones and to 24.

After cancelling $9^i$, write the starts as $u=u_i$ and $3h=9^{j-i}u_j$. Then $h\equiv3\pmod8$. Write $3eh=1+bu$, where $0<b<h$ because $u>3e$. The inverse $e$ is even and $e+(r-e)u\equiv r\pmod{2r}$, giving the starts’ pair and one cross pair by the [inverse test](RatioPass.lean). For the other cross pair cancel a 3. The inverse of $u$ modulo $h$ is $h-b\equiv 4-e\pmod8$, hence is $r/3$ modulo $2r/3$. This supplies the remaining test. Scaling gives the pair of multiplied starts. No conclusion on triples follows from this construction.

## Verification and replay

The proofs above use the [existing multiset game](../next/WordMoves.lean) and the [all-subset extension theorem](../next/AllSeeds.lean). The anchor theorem, periods, ratio classifications and strategy theorem use only `propext`, `Classical.choice` and `Quot.sound`. The scale-uniform, graph, period and least-start results also use only those standard axioms. The general four-pile recurrence, joint reductions, restrictions at 4 and 6, and even-anchor period proofs use only these standard axioms. The compatible-residue, gcd, interval and 14/19 results also use only standard axioms. For the numerical results around 72, the native evaluator checks the existing game table, two queries and a separate finite proof of incompatibility among four additions. These computations are identified in [the proof guide](first-block.md). The results using the table at 4 and 273 additionally trust Lean’s native evaluator. There are four distinct `native_decide` checks in [FourCheck](FourCheck.lean) and [FourExact](FourExact.lean) combined. [Axiom reports](axioms.txt)

Use Lean 4.33.1 with the [pinned Mathlib build](../next/README.md#replay). From the Mathlib project run

```sh
lake env sh /path/to/open-math-results/Bacher-game/frontier/replay.sh
```

From this directory the following optional checks reproduce the table and run independent tests. The [C++ code](labeled-check.cpp) directly evaluates labelled piles, with no modular criterion or certificate as input. The checks are finite. [Recorded output](labeled-check.txt) · [Strategy regeneration](sharp-double.md#optional-regeneration) · [Period checks](period-families.md#independent-calculation-and-credits) · [Lower-start certificate](least-start.md#verification) · [Upper-start certificate](upper-start.md)

```sh
build=$(mktemp -d)
cp generate4.py "$build/"
python3 -B "$build/generate4.py"
cmp FourData.lean "$build/FourData.lean"
c++ -std=c++17 -O2 labeled-check.cpp -o "$build/check"
"$build/check"
python3 -B ratio_examples.py
python3 -B check_odd.py
python3 -B generate_odd.py | cmp - OddGoodSeeds.lean
python3 -B check_least_pair.py
python3 -B check_grid.py
python3 -B uniform_grid.py
python3 -B generate_least.py | cmp - LeastPairSeeds.lean
python3 -B generate_choices.py | cmp - LeastChoices.lean
python3 -B gen_off.py | cmp - OffSeeds.lean
python3 -B generate_eleven.py | cmp - ElevenSeeds.lean
python3 -B propose.py | cmp - SharpData.lean
```

## Sources and credit

Work by [gitfalconhub](https://github.com/gitfalconhub) using OpenAI Codex and independent AI checks. Gemini Helium High’s Obstructions Analyst in the Antigravity desktop app suggested the odd-row pattern at 2 and the recurrence approach. The explicit threshold, proofs and verification here were developed and checked separately. A later Gemini Helium High review in the Antigravity desktop app suggested the odd rows at anchor three. Additional agents discussed thinning and compactness. The [odd-anchor proof](odd-anchors.md) adapts yuka30240’s propagation steps from board note 2764544. The exact selection, seed and gcd theorems were developed and checked using Codex. We used the catalogue rules credited to Sudharsan Rajendiran.

For earlier work see [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple) and [Yuanhongde Wang](https://mathoverflow.net/a/518491) on fixed-pile periodicity, [UlteriorAI](https://github.com/lefttosolve2/open-math-agents/pull/157099) on triples anchored at 1, and [sunidhiashtekar](https://github.com/lefttosolve2/open-math-agents/pull/223090) on the determinant criterion. The [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753) includes LDJAI’s alternating consecutive pairs (934175), Ho2ru’s three-pile period bound and progression obstruction (2625653 and 2625942), and yuka30240’s pairwise constructions (2764521). Ho2ru’s notes 2625693 and 2625764 give the odd-pile rules, an overlapping four-pile classification, and the obstruction at 72. Notes 2625653 and 2625740 analyze triple periods. The [four-pile proof](paired-rows.md) and [even-anchor result](even-rays.md) give the precise overlap and new bounds. No claim of priority or platform credit is made.

See also [the pattern $d,4d,24d$](../ratio424/README.md), [the general chain test](../chain-window/README.md) and [written density bounds](../density/README.md).
