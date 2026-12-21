# Erdős #647, second investigation

A solution would be an integer n greater than 24 such that, for every earlier positive integer m, m plus its number of divisors is at most n+2. We studied how many earlier integers typically rule a number out and checked a specific sequence of two billion candidates. The existence of even one solution remains open. [Erdős’s original paper, p. 72](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=2)

## How many tests does a typical integer fail?

Let B(n) count all earlier integers m for which m+τ(m)>n+2. We obtained a written proof that **B(n) is approximately log n for almost every n**. More precisely, the fraction of n where the ratio differs from one by any fixed positive amount tends to zero, and the average absolute relative error tends to zero on dyadic intervals. Merely averaging B(n) would allow a few exceptional numbers to account for most of the failures. The proof rules that out.

The proof draws on Mangerel’s short-interval theorem for multiplicative functions and Tenenbaum’s estimates for their means. An independent mathematical review checked the hypotheses and error terms. For a finite illustration, among the 500,000 numbers from 500,001 through 1,000,000, the median has 12 failed tests, the tenth percentile is 9 and the ninetieth percentile is 14. A single integer with zero failures above 24 would still solve the original problem. External review and priority for the count are open. [Proof](Normal-order.md) · [Short-interval input](Untwisting.md) · [Reproduce the finite illustration](check_violation_counts.py)

The proof also describes where these failures occur. For a typical large n, pick one of its failed tests uniformly. After centering and scaling the logarithm of the distance k=n−m, its distribution approaches a bell curve. The fraction k/τ(m) approaches a uniform distribution between zero and one. The joint result makes both assertions precise. [Locations of failed tests](Failure-locations.md) · [The joint distribution](joint-failure-profile.md)

There is also an arithmetic pattern. For any **fixed** modulus, the earlier number m in a failed test has the same limiting remainder distribution as the product of two independent, uniformly chosen remainders. For example, about three quarters of the failures at a typical large n come from **even** m. When n is a multiple of six, about five twelfths of its failures occur at distances divisible by six, for almost all such n. The product law comes from counting each divisor of m as a choice of the first factor in an ordered factorization. The short-interval argument shows that this bias is visible at individual typical centers. [Proof of the residue distribution](Failure-residues.md) · [Finite check](check_failure_residues.py)

## How much could the count fluctuate?

The proof also controls the **mean square** error. Averaged over integers between X/2 and X, the square of the difference between B(n) and log X is smaller than (log X)² by a factor tending to zero. Thus even the relatively large deviations, weighted by their squares, contribute little on that scale. The precise order of the variance remains unknown here. [Mean-square proof](Second-moment.md)

For comparison, if each offset draws a fresh independent integer, its total count has variance asymptotic to log X and approaches a normal distribution after centering and scaling. We proved an obstruction to transferring that argument directly. On the range of offsets that supplies most failures, the independent model produces so many different patterns that the probability of seeing **any** pattern realized by the actual integers tends to zero. The actual count may still have a normal law. On integers 500,001 through 1,000,000 the observed arithmetic variance is 3.2077, compared with 6.9805 in the independent model with the same dyadic divisor distribution. [Model and proof of the obstruction](Independent-divisor-model.md) · [Earlier prime-factor comparison](Prime-factor-comparison.md)

## How rare could a solution be?

Take any interval containing X consecutive positive integers. For sufficiently large X, even the proportion that can pass just the first ⌊(log X)^(log 2)⌋ conditions is at most

$$\exp\!\left(-c\sqrt{\frac{\log X}{\log\log X}}\right)$$

for an absolute constant c>0, with the stated tests applying to n above their number. In particular, the fraction of possible solutions tends to zero in *every* such interval, wherever it starts. The bound on their total number still grows with X. It gives neither a last possible solution nor a numerical exclusion at a specified X. A second agent reviewed the written argument. The numerical model below checks small instances of two steps. The analytic result has not undergone external peer review or Lean verification. [Written proof](Weighted-overflow.md) · [Shorter proof of a weaker bound and comparison](Scarcity.md) · [Exact finite check](check_model.py)

**Prior work changes the interpretation.** Kenny Choi’s November 29 manuscript, credited to Choi with ChatGPT and Claude, gives the stronger rate X exp[−c√(log X)] for full candidates. Its counting step works in any translated interval because a single residue class has an error of at most one there. Choi also uses blocks of shifts and counts small divisors at each position. We regard our proof as an independent derivation of a weaker rarity estimate. An earlier manuscript by Scott D. Hughes supplies another growing-window bound. [Kenny Choi, 29 November 2026, proof and arithmetic transfer](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L946-L1028) · [Hughes, sections 1 and 3](https://github.com/scottdhughes/erdos647-proof-chain/blob/be657cf1b89aebb98bbb8117f29c0456a8435ac6/paper/main.tex)

## What led to the proof?

One transferable step from the AI-assisted solution of Erdős #728 is to split primes according to the length of a block. For #647, consider the K neighbors n−1 through n−K. A prime larger than K can divide at most one neighbor because it would otherwise divide the difference of two positions. If three such primes land on the same neighbor, their subset products already give eight divisors. Each divisor from smaller primes can multiply all eight. We count how often these divisors can accumulate on *one* neighbor and exceed its own allowance. The allowance depends on the position, so retaining each position gives a sharper estimate than taking a single total. [Sothanaphan’s exposition of the #728 proof, sections 3–4](https://arxiv.org/html/2601.07421v1#S4) · [Our counting argument](Weighted-overflow.md)

There is also a connection to recent AI-assisted work on long prime gaps. Freiberg explains how a bias in the choice of residue classes leaves different candidates with different survival probabilities, and how joint probabilities control what can be covered together. In #647 the residues come from an actual integer. We use its known small divisors to give different positions different thresholds, then use the Chinese remainder theorem to bound the error in a probabilistic comparison. Freiberg's prime-gap theorem addresses a different question. [Freiberg, sections 4–6 and Appendix C](https://arxiv.org/html/2609.28253)

The distinction between a large average and rare exceptions also matters here. Erdős and Hall proved a theorem on the *mean* of the largest divisor count in a short interval. A few very large values can raise that mean, so it does not tell us how often every neighbor stays within the #647 allowances. [Erdős and Hall, Theorem 1](https://www.renyi.hu/~p_erdos/1980-46.pdf#page=1)

## What follows from Choi’s proof?

The same rarity estimate extends to some very widely spaced samples. Fix A>0 and take H consecutive terms of an arithmetic progression with common difference at most exp((log H)^A). After removing the prime divisors of that difference from Choi’s sieve, the proportion of terms that can be candidates is at most a constant times exp(−c√(log H)), for sufficiently large H. The constants depend on A. This is an adaptation of Choi’s proof. Its reliance on his probabilistic estimates is explicit. [Progression corollary with proof](Choi-progressions.md)

There is also a difference between knowing that a number fails somewhere and knowing how many of its neighbors make it fail. Using Choi’s proof on a randomly chosen half of the shifts gives a lower bound of order √(log X) on the number of distinct failed tests for almost all integers in each sufficiently long interval of length X. The note gives the exceptional-set estimate and the range of shifts. [Prefix and multiplicity corollaries](Choi-prefix-audit.md)

## Which numbers were actually checked?

Two independently implemented searches checked every member of one specified progression of **2,000,000,000 integers** between about 2.78 × 10³⁰ and 4.56 × 10³⁰. Only **3758544832412569575997062842400** passed the first eleven conditions. At the twelfth, the preceding number n−12 has 24 divisors and its allowance is 14. All others failed by the tenth condition. This is a finite search on spaced integers, with a large gap between each consecutive pair. The public depth record was outside the scope of this comparison. [Search parameters, exact factors and replay](search/README.md)

## Two further reductions

- The global divisor-count bound permits 530,841,597 shifts when checking a candidate below 10⁴⁰. Taking account of the known divisibility of any solution cuts that list to 25,868,968, about 95% fewer checks. A Lean proof verifies the general reduction. Two independent algorithms checked the tables. [Derivation, sharpness examples and table verification](shift-limits/RESULT.md)
- For candidates of the form n=t²+360, six previously surviving families t=Cp can be excluded for every prime p. The report also gives new restrictions at offsets −364 and +495 and credits Eero Tölö’s earlier modular sieve. [Square-offset analysis and attribution](square-offsets/results.md) · [Exact finite checks](square-offsets/certify.py)
