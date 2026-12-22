# Testing two additions at once

Fix any finite set A of positive heaps in [Bacher’s game](https://mathoverflow.net/questions/401753). Call a finite set good if the player to move loses on every nonempty subset. Define J(x,y) to mean that A together with x and y is good.

## Criterion

An infinite set T of positive integers disjoint from A with J(x,y) for every two distinct members exists if and only if there is a compatible residue system ξ such that

    Near ξ (fun x => Near ξ (fun y => J(x,y))).

Here Near means that every congruence neighborhood contains arbitrarily large hits. Both quantifiers use the same ξ. This criterion replaces the search for an infinite set of mutually compatible additions by a one-variable test at a chosen phase. Finding that phase and proving enough hits may still be hard.

One can also prescribe a set S from which all additions must be taken. In this case require x in S in the outer test. The inner test may still use arbitrary integers y.

### Proof

Given an infinite set as required, extract a compatible accumulation point. In each neighborhood choose x arbitrarily far out from the set. Then in any other neighborhood choose y from that same set above both x and the requested bound.

Conversely, fix ξ. For each positive x the test J(x,y) is eventually periodic in y by the fixed-seed periodicity theorem applied to A together with x. If this test has arbitrarily close hits at ξ, then the test holds everywhere in some neighborhood of ξ above a fixed threshold. This is the decisive step.

Select increasingly large outer hits x from S above all of A, requiring each new term to lie in the intersection of the finitely many neighborhoods from the earlier terms and beyond their thresholds. The sequence can simultaneously be made to tend to ξ. Each pair then passes J.

### Equivalent test using cores

The outer hits can instead be tested individually. For arbitrarily large x arbitrarily close to ξ require both of the following.

1. A together with x is good.
2. For each C contained in A, the multiset C together with x and y is a loss for arbitrarily large y arbitrarily close to ξ.

The empty C gives the ordinary pair test. The y in each such test may depend on C. Each fixed row is eventually periodic, so all these conditions can be required simultaneously when choosing a later outer hit. Subsets of A together with x pass by the first condition. Subsets involving y without x pass when y itself is selected as a new outer hit.

## One evaluation per outer candidate

For any fixed positive $x$ write $d(x)>0$ for a period of $J(x,\cdot)$ starting at $N(x)$. Once the residues $\xi$ have been chosen, the inner condition is equivalent to one game test on the full set of subsets. Use the second addition

$$
y=d(x)N(x)+(\xi\bmod d(x)).
$$

This representative is in the periodic region. It has the same outcome as every larger representative of the same class. To impose any further modulus $m$ in the definition of Near, choose an integer above the required bounds in the class of $\xi$ modulo $m d(x)$. The formal theorem [joint_evaluate](JointEvaluate.lean) accepts **any** family of verified periods and thresholds. For actual positive distinct heaps one may increase the threshold so the representative exceeds $x$ and the seed.

### An explicit formula when the seed is 1 and 2

The following condition is necessary and sufficient for infinitely many larger additions, approaching a given $\xi$, such that **any two** of them together with 1 and 2 give a good set.

For arbitrarily large $4p$ arbitrarily close to $\xi$, check the good-set predicate at

$$
\{1,2,4p,\ 8p(p+1)+(\xi\bmod 8p)\}.
$$

Indeed every addition above 2 must be a multiple of four. For fixed $p>0$ the [four-pile result](first-block.md) gives period $8p$ from $8p^2+4p+2$, so this smaller representative already suffices.

In the special case $\xi=0$, the proposed sequence must eventually consist of multiples of each fixed integer. The criterion becomes especially simple.

**Every positive integer $m$ must divide at least one positive $p$ for which $(1,2,4p,8p(p+1))$ is a P position. This condition is also sufficient.**

The [aligned test](Row12Chain.lean) supplies all proper subsets automatically. To impose an arbitrary lower bound $B$ as well, apply the condition to $m(B+1)$. This is an infinite family of finite tests. Whether all $m$ work is open here. For example the failure at $p=18$ does not exclude other multiples of 18. The criterion concerns two fresh additions at a time. Bacher’s full question requires any finite number of them.

[JointTwelve.lean](JointTwelve.lean) proves this as `BCert.Row12.zero_iff` using the all-subset version of the aligned test, as well as the general fixed-limit formula in `compatible_iff`. Both depend only on standard Lean axioms.

## The one-heap seed {4}

Fix r equal to 1 or 3. For every b>4 congruent to r modulo 8 let

    N(b) = b + 8b(12+b).

Include b in Bᵣ precisely when the three-heap position (4,b,N(b)) is a loss. This single ordinary game suffices because P(4,b,n) has period 8 from b(12+b) onward. The test samples b’s own residue.

The following are equivalent.

* There is an infinite set of integers above 4 congruent to r modulo 8 for which every pair of distinct additions together with 4 is good.
* There is an infinite subset of Bᵣ on which every ordinary pair is a loss.

For the forward implication isolate each b and take a later member beyond its threshold to obtain the self-return test. The reverse implication amounts to thinning the pair family so each later member exceeds every earlier threshold. The Lean proof factors the selection through a compatible accumulation point, and also proves the fixed-phase version with the ordinary phase-pair test.

This equivalence does not establish that Bᵣ is infinite or contains an infinite pair family. It places no condition on triples made entirely of new members, which are needed for the full game question.

## Sources and Lean entry points

The game convention follows Sudharsan Rajendiran’s statement. The compatible-system and thinning tools are those of the project’s `PairLimit`, `ArityLimit` and `ExtractLimit` modules. The proof uses the existing fixed-seed periodicity work in `AllSeeds`, related to [Wang’s answer](https://mathoverflow.net/a/518491) and [Toolbloxindex’s recurrence](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple). For prior phase discussions see Ho2ru and yuka30240 on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753).

After `ExtractLimit.lean`, compile `JointLimit.lean` and `JointCores.lean`. The main theorems are `BCert.Residues.joint_limit_iff`, `joint_in_iff`, `joint_iff` and `joint_core_iff`. For the single evaluation formula compile `JointEvaluate.lean` after `JointLimit.lean`, then `JointTwelve.lean` with `Row12Admission.lean` available. For the optional specialization compile `JointFour.lean` after `FourSeed.lean` and `RayExclusions.lean`, then `JointClique.lean`. Their main results are `joint_four_iff` and `four_clique_iff`.
