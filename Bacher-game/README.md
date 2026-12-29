# Roland Bacher’s subtraction game

**[Counting changes using equal and opposite answers](frontier/single-labels.md)** · A one-bit recurrence gives an upper bound from the preceding row. Prove the best count from disjoint conflicts and compare two calculations through row 1,760.

**[Two short tests and eleven thirtieths](frontier/eleven-thirtieths.md)** · Under the failure hypothesis, both 20-edge intervals from sites 51 and 71 require eight changes. Prove 44 per 120 edges and check upper estimates on 628 rows.

**[Seven twentieths on prescribed intervals](frontier/seven-twentieths.md)** · If the pair family fails, certain rows must change at least 42 times per 120 edges from site 51. Control the loss at arbitrary offsets and [compare changes in two rows](frontier/cross-lag.md).

**[One third from the earlier reading](frontier/one-third.md)** · If the pair family fails, some rows change at least 40 times per 120 edges from site 27. Prove this at every reading from the earlier time and connect it to both upper estimates.

**[Upper bounds from adjoining intervals](frontier/overlap.md)** · Hide the starting answers and propagate at most three outputs per input word. Longer histories and larger intervals refine the estimate. The proof covers every ordinary interval and every positive reading.

**[Three tenths at the earlier reading](frontier/extra-edges.md)** · If the infinite pair family fails, some rows have 34 retained changes per 120 edges and at least 36 changes at every reading from one step before the final updates.

**[Simultaneous variation constraints](frontier/classes.md)** · The no-family hypothesis restricts many rows at once. Count wrong marked answers, including shared factors, and derive a near-one-third rate per sampled edge along selected prime powers in almost all progression classes.

**[Two prescribed centers and a 4/15 bound](frontier/six-rows.md)** · If the pair family fails, selected prime powers retain at least 32 of every 120 edges in a prescribed stretch starting at 29. The earlier bound gave 30.

**[Counting changes in a chosen interval](frontier/interval-traces.md)** · A two-sided estimate and a certificate for individual edges. In a separate legal-move test the refined upper count is exact for every 5 ≤ k ≤ 960. The infinite case remains open.

**[Tracing each change through earlier readings](frontier/rise-paths.md)** · A signed count with no splitting or merging. One test needs only the preceding row. Another stays below one quarter of the available changes for every 35 ≤ k ≤ 960. Growth for unbounded rows is open.

**[Bounding changes from the mixed rows](frontier/open-intervals.md)** · An interval bound using a single earlier stretch of the mixed target row. Lean also verifies a case where the second preceding row is essential. The growth rate remains open.

**[When changes share an earlier position](frontier/shared-positions.md)** · Count overlaps across several rows exactly. A separate upper bound from one earlier stretch and the preceding row is below one quarter for 43 ≤ k ≤ 960. Its asymptotic rate remains open.

**[Counting changes along diagonals](frontier/diagonal-count.md)** · Bound the final variation from one earlier reading and the preceding row. The explicit test at time ⌈k/7⌉ passes for every k from 35 through 960. Its extension to unbounded rows remains open.

**[An interval with an earlier reading](frontier/moving-time.md)** · For k = 3q or 3q+1, every final answer from k−2q+4 to k−q−7 is already fixed at q−1. An older row can certify an even earlier reading. Includes Lean proofs and a direct test through k = 960.

**[One reading earlier on the last two thirds](frontier/suffix-copy.md)** · In rows k = 3q+1, the final change count on any interval from site q+2 onward exceeds the earlier count at q−1 by at most one. Includes a Lean proof and tests for the two-addition family.

**[Two changes that must stay in place](frontier/retained-changes.md)** · A Lean proof links the initial triangle to changes that must persist from the earlier reading q−1 under failure of the two-addition family.

**[A nine-bit test](frontier/nine-bits.md)** · Lean forces one of three earlier words on selected prime rows under failure of the two-addition family. A version for arbitrary widths gives six changes per eight edges.

**[A quarter test before the final update](frontier/quarter-test.md)** · Lean proves that failure of the two-addition family requires earlier variation approaching 25/99 on selected prime powers.

**[Four new starts in 18 sites](frontier/packing.md)** · Lean lowers the last-update allowance to a leading coefficient of 4/27 and gives a necessary 18 percent test on the earlier word.

**[Two earlier words bound the changes](frontier/fast-rates.md)** · A signed bound for every interval, an exact maximum under the run rules and a count of good fourth heaps.

**[Changes and good fourth heaps](frontier/five-marks.md)** · A finite guarantee, tests in the opposite direction and a bound on how far apart the required rows can be if the two-addition family fails.

**[Counting changes with different starting times](frontier/time-paths.md)** · Signed bounds using just the preceding row, a two-pass computation, and a proof for partitions. In a finite check the two-score test stays below 30% from 63 through 612.

**[Distinct positions for new drops](frontier/drop-keys.md)** · Two bounds on changes, a six-site exclusion at the second reading and three necessary losing positions. The numerical 30% threshold for large rows remains open.

**[Directed changes through all updates](frontier/directed-changes.md)** · Two signed bounds on every interval and a test using only rises and falls of projected words. A separate legal-move check covers rows through 416.

**[Two necessary changes on aligned rows](frontier/two-creations.md)** · Two disjoint triples must be created after the first reading if the pair target fails. A separate interval bound counts each source location at most twice.

**[Exact changes on the equal-heap boundary](frontier/equal-heaps.md)** · For heaps 1, 2, x, x there are exactly four changes per aligned eight steps from x = 8, with a sharp bound on every interval. The off-diagonal problem remains open.

**[The last update in every residue class](frontier/common-bound.md)** · For k ≥ 12 the final increase in variation is at most 4 + 2⌊k/12⌋. A stronger bound uses earlier rows. Variation before this update remains open.

**[An isolated drop and three earlier rows](frontier/isolated-drop.md)** · For multiples of three a failed test certifies no change. For k = 3q + 1 ≥ 16, Lean bounds the increase on every interval by 2 + 2⌊(k+2)/12⌋ and gives sharper bounds using earlier answers.

**[At most two extra changes when 3 divides k](frontier/opening-bound.md)** · For k ≥ 12, Lean bounds the final increase by disjoint 001 triples. When 3 divides k, the last step can fill at most one interval, so any window gains at most two changes.

**[An earlier guaranteed period](frontier/earlier-phase.md)** · Lean proves [agreement on the last 2⌊k/3⌋ answers](frontier/suffix-transfer.md) at an earlier reading. Across the full string, drops come from distinct edges of two explicit inputs. The limiting rate remains open.

**[Reading overlapping intervals](frontier/interval-bound.md)** · Lean proves the [locations of final drops](frontier/fixed-drops.md) persist in an earlier word and gives a sharper bound on changes. The four-pass test is exact for independent input fillings. The asymptotic rate remains open.

**[An earlier word bounds the changes](frontier/run-bound.md)** · Lean bounds the final number of changes by the number of runs on a cut chosen by earlier rows. A [five-bit test](frontier/five-bits.md) gives a separate obstruction. The 30% rate is a finite observation.

**[An exponential test on odd sites](frontier/rare-strings.md)** · Lean proves a sufficient condition using six ones at successive odd positions and [bounds changes using earlier rows](frontier/propagation.md). The large-prime hypothesis remains open.

**[Narrow strips and a two-column test](frontier/narrow-strips.md)** · Lean proves two sufficient tests for infinite pair compatibility. Both read a small part of the preceding row. Includes the direct legal-move comparison through row 1760.

**[A conditional lower bound approaching one third](frontier/third.md)** · If no infinite family of pairwise compatible additions exists, selected prime powers would require nearly one change in three in every sufficiently long interval. Lean checks the proof for any fixed target fraction below one third.

**[Predicting changes from the preceding row alone](frontier/history.md)** · A finite slice of an earlier row certifies an upper bound before the target row is evaluated. Includes a Lean proof and a separate direct check through row 1760.

**[Almost one quarter of the edges](frontier/quarter.md)** · The earlier one-in-22 test improves to any fixed fraction below one quarter. The Lean theorem is conditional on the failure of infinite pair compatibility.

**[Bounding changes from the preceding row](frontier/selector.md)** · Lean proves a bound using one earlier window and one binary sequence from the preceding row. It includes only one extra change for the endpoints, independent of the distance between windows.

**[How often Bacher’s answers would have to change](frontier/frequency.md)** · Lean proves a conditional lower bound of one change per 22 edges on long intervals in selected prime-power rows. Finding an interval below this threshold on suitable powers would suffice for the pair question.

**[One long constant stretch in Bacher’s game](frontier/prime-power-runs.md)** · Lean proves a sufficient condition on selected prime-power rows and a [local bound on the number of changes](frontier/window-cost.md). The required growth of constant stretches remains open.

**[Two opposite ends in Bacher’s game](frontier/twin-ends.md)** · Lean reduces an infinite pair-compatibility question to ruling out one pattern of five ordinary positions on certain progressions. The exclusion itself remains open.

**[Earlier repetition in Bacher’s game](frontier/earlier-rows.md)** · With heaps 1, 2, 72 and a varying fourth heap, the answers repeat every 144 starting at 982. The general proof also gives an exact formula for changes within a row. The frequency bound remains open.

**[Shared partners in Bacher’s game](frontier/partners.md)** · Six choices for the third number admit the same arbitrarily large prime partners. A general theorem reduces an infinite sequence of compatible pairs to arbitrarily long runs of finite tests. The infinite-set question remains open.

**[An unlimited last multiplier in Bacher’s game](frontier/unlimited.md)** · For each multiple of six from 12 through 144, the sets $\{d,dx,4dx,8cdx\}$ are good for every positive $c$ and $d$, with $x$ the chosen multiple. A sufficient test reduces the proof to two or three finite positions per scale. Each choice of $c$ gives a separate set. The infinite-set question remains open.

**[Good sets from even scales in Bacher’s game](frontier/even-chains.md)** · For each fixed power and all sufficiently large even scales, two four-element families allow every individual last multiplier up to that power. [Proof for every exponent](frontier/every-power.md) · [Why the fifth pile needs a separate test](frontier/five-pile-test.md)

**[Three tests for building larger Bacher sets](frontier/new-directions.md)** · A good triple that fails at every scale when 1 is added, a necessary condition for failure of the two-addition construction, and a period divisor for all scalings of the good pairs through 82.

**[A stronger period constraint](frontier/full-period.md)** · Each possible loss of a factor of three forces a restriction on every sufficiently large addition.

**[Periods for any number of starting piles](frontier/factor.md)** · A general divisibility test and a sharper conclusion for two residue classes, with credit to Ho2ru for the pair obstruction.

**[A short test and an exact period](frontier/rays.md)** · For even a and b congruent to ±1 modulo a, a window of length 2a decides unboundedness for good pairs with a < b.

**[Sharp thresholds for additions](frontier/pairs83.md)** · Every good pair through 82 has infinitely many additions. The pair {4, 83} has exactly 60.

**[A restriction on repeated patterns](frontier/copies.md)** gives a common prime for the scales of a hypothetical infinite family. Examples include 1, 2, 72 and 3, 4, 24.

**[Exact additions and optimal periods](frontier/patterns.md)** for all starting sets through 16. From 609 onward, the smallest shared period is 2,882,880. The same rules apply in units of any common scale.

**[Every starting set in 1–16](frontier/sixteen.md)** · A starting set contained in 1–15 with even one choice always has infinitely many. At 16 the first two exceptions appear. Lean also checks the exact good supersets of each exception.

**[The first scale with infinitely many additions](frontier/scales.md)** · For 12, 16 and 96 an extra progression appears. Each term can be added on its own. Some pairs of terms already fail.

**[The complete list for 3, 4 and 24](frontier/joint.md)** · There are 92 ways to add two numbers and no way to add three. Of the 163 good sets containing these anchors, 104 cannot be enlarged by any positive integer.

**[A finite list of seventy extensions](frontier/seventy.md)** · With 3, 4 and 24, the last possible addition is 3,360. The proof certifies only the outcomes needed for a decision. It excludes every infinite good set containing this triple.

**[Scaling 3 and 10](frontier/sharp-grid.md)** · With no divisibility condition on the new heap, the least eventual period for 6 and 20 is 240. For 33 and 110 it is 15,840. The proof determines the optimal common multiplier for all scales. [The first blocked pair is 7 and 12](frontier/least-pair.md) · [Explicit odd-anchor threshold](frontier/odd-bound.md)

**[Exact periods for every odd anchor paired with three times that anchor plus one](frontier/odd-anchors.md)** · For 5 and 16 the least eventual period of the third-heap test is 160. Every positive multiple of 160 works individually. [Exact counts](frontier/odd-family.md) · [Three complete lists](frontier/odd-good.md) · [Propagation to other triples](frontier/odd-three.md)

**[The three forms of a possible solution](frontier/gcd-patterns.md)** · Lean verifies a reduction for every infinite candidate. A second [criterion](frontier/prescribed.md) applies to any prescribed starting set. The infinite question remains open. [Exact periods for 14 and 19](frontier/period-1419.md) · [Compatible remainders](frontier/limits.md) · [Five interval cases](frontier/interval-seeds.md)

**[Why 72 is the first obstruction](frontier/first-block.md)** · With 1, 2 and 72, both 96 and 120 work individually. They cannot be added together. Lean verifies every larger individual addition, the sharp result for smaller third numbers, and the restrictions on scaled copies. [Four-pile proof](frontier/paired-rows.md) · [General gap restriction](frontier/forbidden-differences.md) · [Single eventual residue at 4](frontier/anchor-four.md)

**[All scales and all residues](frontier/dilations.md)** · Uniform period bounds for every finite seed. [Sharp periods for ratios 2, 4, 6](frontier/period-families.md) · [Prescribing pair outcomes](frontier/pair-universality.md) · [The smallest doubled pairs](frontier/upper-start.md)

**[General restrictions and sharp examples](frontier/README.md)** · Lean proofs for every positive anchor, the least odd partner of 4 admitting arbitrarily large odd additions, and a sharp example for doubled pairs. [Three numbers that stop a divisibility chain](ratio424/README.md) · [Chain test for every finite seed](chain-window/README.md) · [Written density estimates](density/README.md)

**[Unique extension and general periodicity](next/README.md)** · The only good addition to {1, 2, 12, 72} is 96. The Lean development also covers every finite starting set and a restriction on consecutive multiples.

Start with a collection of positive integers. On a turn, pick two of them and subtract the smaller from the larger. If they are equal, remove one copy. The player who is left with just one number loses. Bacher asks whether there is an **infinite** set for which the second player wins from **every** nonempty finite subset. The infinite-set question is outside the scope of these results. [Original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm) · [Left to Solve](https://lefttosolve.com/p/mo-401753)

## Can Bacher’s six numbers grow?

Bacher showed that all 63 nonempty subsets of **1, 2, 4, 8, 16, 32** lose for the player to move. Our computation proves that **every possible seventh positive integer** creates a winning subset. For some choices this appears only when all seven are played together. For example, after adjoining 247,808, the second player wins from every proper nonempty subset, but the first player wins with all seven. The proof records finite bounds on the outcomes of each repeating residue class and checks that the game rules preserve those bounds. [Proof, code and verification](six-set/README.md)

Earlier work on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753) includes snowmanonice’s proof of maximality of the six powers of two (2072171) and LDJAI’s exact test for {1,2,4,8}, the winning move for {1,2,128,256} and the progression obstruction (932505 and 934175). The classification below identifies when an added seventh number first fails at the full seven-pile test.

[Exact seven-pile classification](seven-obstruction/README.md) now covers every possible extra number. There is one exceptional choice and six infinite progressions for which only the full set wins. A C++ checker verifies the interval calculation, Python independently checks the smaller game, and Lean proves the scaling and arithmetic steps.

Scaling gives a restriction on an infinite candidate. If it contains $d,2d,4d,8d,16d,32d$, it can contain no **other multiple of $d$**. Indeed, dividing those seven entries by $d$ preserves every move, so the six-number result supplies a winning subset. In particular, a candidate built from powers of two cannot include six consecutive exponents with any larger exponent.

## A complete answer for one class of triples

For a starting position (1,a,b), two odd numbers a,b give a second-player win. Opposite parities give a first-player win. With a,b both even, the outcome is exactly the same as for the two-number game (a,b). The proof covers repetitions in subsequent positions. It also applies to (d,da,db), since scaling all the numbers preserves every move.

As a consequence, all one-, two-, and three-element subsets of the infinite set of powers of two are second-player wins. The same holds for every increasing sequence in which each number is divisible by twice its predecessor. For four numbers the first player can already win. One example is (1,2,128,256), where the only winning move replaces 256 by 255. [Triple classification and proof](triple-classification.md) · [Lean verification using the catalogue’s rules](lean/README.md) · [Independent check of every triple with a,b at most 100](check_examples.py)

## A search for seven numbers

An exhaustive search considered every seven-element subset of the integers from 1 through 600. First we evaluated the legal moves from every two- and three-element position with entries in this range, including repeated entries. Only 1,262 seven-element sets pass every two- and three-element test. Every one of those 1,262 sets has a four- or five-element subset from which the first player wins. Multiplying all entries by the same number preserves the outcome. This reduces the winning examples needed for verification to 298 distinct normalized subsets.

The verifier regenerates the list of 1,262 candidates. For each of the 298 witnesses, it evaluates moves bottom-up in the finite box bounded coordinatewise by that starting position. The sorted tuple decreases coordinatewise under a move when a deletion is recorded as a leading zero. At least one entry strictly decreases, so the table order is valid. The verifier then checks that each candidate contains a scaled witness. It also compares the enumeration at 32 with a separate recursive implementation of the game. This finite result does not cover sets with entries above 600. [Replay script](census/verify.py) · [List of witnesses](census/winning-subsets.txt)


Through 120 there are exactly four six-element sets with the required property. Three are scaled copies of Bacher’s example. The fourth is {1,2,4,8,32,80}. For that fourth set, every additional positive integer tested through 1,048,576 creates a winning subset of at most five. A separate search covered all 2,556 pairs of individually eligible additions through 4,096 to {1,2,4,8,16}. [Other six-number sets, limits and verification](other-seeds/README.md)

[The first six-pile obstruction for the 80 seed](other-seeds/first-six-pile-obstruction/README.md) extends this search to 2,239,232 and gives the unique winning move in the obstructing subset.
