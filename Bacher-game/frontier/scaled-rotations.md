# Period divisors for scaled Bacher pairs

Write $E_S(n)$ for the assertion that $n>0$, $n\notin S$, and every nonempty subset of $S\cup\{n\}$ loses for the first player. An eventual period is an integer $p\ge 0$ with $E_S(y+p)\iff E_S(y)$ for every sufficiently large $y$.

**Theorem.** If $0<m<k$, the pair $\{k,m\}$ is good, and $k/\gcd(k,m)\le82$, every eventual period of $E_{\{k,m\}}$ is divisible by $\operatorname{lcm}(2k,2m)$. The period is taken over all positive additions. The bound applies to every common scaling of a good pair through 82, including additions outside the common grid.

The statement supplies a required divisor. Whether that divisor itself is a period is a separate question. Nothing here permits simultaneous additions or settles Bacher's infinite-set question.

## Why a single rotation test controls every scale

Let $S$ be a nonempty finite set of positive integers and $R=\operatorname{lcm}(S)$. Suppose that some $x>0$ supports arbitrarily large successes $z\equiv x\pmod{2R}$. Suppose also that for some $a\in S$ and $t\in\{1,2\}$ the two-pile position

$$
(3a,\;3x+2Rt)
$$

fails the losing-position test. This is a position of the game. The two piles need not be distinct.

Take any positive integer $d$ and an eventual period $p$ for the unrestricted indicator of $dS$. Choose one of the successes $z$ so large that $dz$ is in its periodic tail. Scaling preserves the initial success. Thus for each $b\in S$, all pairs $(db,dz+ip)$ with $i\ge0$ lose. Ho2ru's progression obstruction gives $2db\mid3p$ for every $b$. Taking their least common multiple yields $2dR\mid3p$.

If $2dR\nmid p$, the index-three lemma gives $dR=3w$ and $\gcd(p,2dR)=2w$. Since $a\mid R$, also $\gcd(p,2da)\mid 2w$. The positive integer $y=dx+2wt$ is congruent to $dz$ modulo this last gcd. The pair transfer lemma then forces $(da,y)$ to lose. Triple both piles and use $3w=dR$ to obtain the losing position

$$
(3da,\;3dx+6wt)=d(3a,\;3x+2Rt).
$$

Cancel $d$ by scaling invariance. This contradicts the hypothesis. In particular the argument covers scalings divisible by three even when $3\nmid R$. It does not assume that every successful addition is divisible by $d$.

The general Lean lemmas in **Rotate.lean** accept any natural $t$. The numerical checker uses only 1 and 2. **RotateTest.lean** reduces a positive second pile to its representative in $1,\ldots,2a$ for a first pile $a$, then checks the forced subtraction sequence including its terminal tie.

A second general consequence, **BCert.Single.tripled_tail** in **RotationTail.lean**, is useful even without an unboundedness hypothesis. If an eventual period for $S$ misses $2R$, then at every success $x$ in that periodic tail and for each $a\in S$, the pair $(3a,3x+2Rt)$ must lose for every natural $t$. This uses only the standard three axioms.

## Finite certificate

For each primitive good pair, start at the existing witness supplied by PairData.lean and look for an offset from 0 through 74. At a candidate $x$, let $P$ be the supplied triple-row period. PairRecovery.works checks that the seed is good, that the addition is fresh and that every subset row passes at $x$ in its repeating part with stride $P(2R)$. PairRecovery.progression gives unbounded successes with the required residue. The same candidate must pass the failed-rotation test. A row is used only after all those checks succeed. **RotationBook.lean** verifies that every bounded pair is either certified bad or a positive common scaling of a successful row. There is no assumption that the plan contains all primitive pairs.

The independent arithmetic check **scale_check.py** uses the public Python recurrence arrays and Euclidean quotient parity from pair_census.py. The finite offsets are a witness search bound. They do not truncate any game or quantifier over periods.

The cross-check found 1,047 primitive good pairs and 1,685 good pairs in total. The original witness suffices in 949 primitive rows, and 98 need a later witness. Two pairs use the full offset of 74. For (29,15) the witness changes from 1516 to 1590 and the failing test uses a=15, t=2. For (42,25) the change is from 328 to 402 with a=42, t=1. See [the check output](construction-checks.txt).

## Verification status

Lean 4.33.1 checked the complete statements **BCert.Single.pair_full**, **pair_scaled_full** and **pair_reduced_full** in **Rotation82.lean**. The first treats pairs with larger pile at most 82, the second handles arbitrary positive scales and the third only bounds the size of the reduced pair. Each uses propext, Classical.choice, Quot.sound and exactly one compiler-trusted finite decision **LocalWindow.rotation_data._native.native_decide.ax_1_1**. The numerical certificate in **RotationData.lean** rechecks the underlying game tables and the new witness condition together. General soundness lemmas in **Rotate.lean**, **RotateTest.lean** and **RotationBook.lean** use only the standard three axioms. The final theorem is therefore a Lean proof with an explicitly disclosed native computation.

## Dependencies and credits

See the [base sources](https://github.com/gitfalconhub/open-math-results/tree/4d050d3906230cc3681fde3290a870773c888447/Bacher-game/frontier). The proof uses the formal game conventions of Sudharsan Rajendiran, the scaling lemma, the fixed-pile approach of [Yuanhongde Wang](https://mathoverflow.net/a/518491) and the progression obstruction of [Ho2ru (Left to Solve note 2625942)](https://lefttosolve.com/api/desk/board?problem=mo-401753). The guard against a missing factor of three is the existing ThirdAnchor.index_three argument. The forced-move evaluator adapts the local evaluator in [ThirdCore.lean](ThirdCore.lean). Existing row construction, local-window proof, tables and progression proofs are reused unchanged. The new ingredient is the tripled rotation test at arbitrary common scale. No priority claim is made.

## Replay order

See [the commands and trust scope](new-directions.md). [RotationAudit.lean](RotationAudit.lean) imports the finished modules. [Recorded theorem statements and axiom reports](rotation-audit.txt) · [Independent checks](construction-checks.txt)
