# The least period for adding a number to a doubled pair

Let $p,z$ be positive integers. In [Bacher’s game](https://mathoverflow.net/questions/401753), let $H_p(z)$ mean that $z$ is different from $p$ and $2p$ and every nonempty subset of $\{p,2p,z\}$ is P. The freshness condition matters because a duplicate is no addition at all.

**The least period of $H_p$ is exactly $4p$, starting at $z=1$. Every eventual period is a multiple of $4p$.**

For example, at $p=19$ the successful additions in the first period are $28,43,60,70,73,76$. Adding a multiple of 76 preserves the result.

## Proof

Use $P$ to denote losing for the next player. The key identity, for every $z>0$, is

$$
P(p,2p,z+2p)\iff P(p,z)\land\neg P(p,2p,z).
$$

First $P(p,p,z+p)$ is equivalent to $P(p,z)$. Deleting a copy of $p$ reaches the pair $(p,z+p)$, which has the opposite outcome to $(p,z)$. The other move reaches $(p,p,z)$, where deleting a copy of $p$ recovers $(p,z)$. This proves the equivalence.

From $(p,2p,z+2p)$ the three possible followers are $(p,p,z+2p)$, $(p,2p,z+p)$ and $(p,2p,z)$. The first has the opposite outcome to $(p,z)$. When $(p,z)$ is P, the second is N because reducing $2p$ to $p$ gives a P position by the preceding paragraph. The third remains to be tested, proving the identity.

Applying the identity twice shows that $P(p,2p,z+4p)$ is equivalent to $P(p,z)\land P(p,2p,z)$. The pair tests already include $P(p,z)$ and both pair tests repeat after a shift by $4p$. These tests automatically reject $z=p,2p$. This proves periodicity.

The value $z=4p$ passes. Indeed the pairs pass directly, while $(p,2p,2p)$ is N because removing a duplicate reaches a P pair. The identity proves the required triple. Every positive multiple of $4p$ therefore passes.

Suppose a translation by $m$ preserves $H_p$ beyond a threshold. Begin at a multiple of $4p$ above the threshold. The whole arithmetic progression of step $m$ now passes the pair test against $2p$. The reflection lemma in `PairWindow.aligned` gives $4p\mid m$. This proves minimality.

## Scope and background

[DoublePeriod.lean](DoublePeriod.lean) proves the recurrence, its equivalence to the required subset tests, and the least-period assertion using only standard Lean axioms. [check_period.py](check_period.py) independently computes the game by direct moves, including ties, for an additional check through $p=20$.

For previous eventual-period arguments see [Yuanhongde Wang’s answer](https://mathoverflow.net/a/518491) and [Toolbloxindex’s fixed-pile work](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple). [Left to Solve board notes](https://lefttosolve.com/api/desk/board?problem=mo-401753) include Ho2ru’s analysis of triple recurrence periods (#2625653). Here the doubled-pair recurrence supplies an explicit least period and no transient for fresh additions.
