# A short test and a sharp period for extensions of two piles

Let $2\le a<b$, with $a$ even and $b\equiv 1$ or $-1\pmod a$. Assume $\{a,b\}$ is good in [Bacher’s game](https://mathoverflow.net/questions/401753). Every nonempty subset of a good set is a loss for the player to move. Write $P$ for this losing outcome of a position. An addition $x$ must be positive, fresh and leave the enlarged set good.

**If $a$ is a power of two and there are infinitely many additions, the least eventual period of their indicator is $2ab$.** For example, when $a=4$ and $b$ is odd, the least period is $8b$ whenever the pair is good and the choices are unbounded. This explains the periods 520, 584 and 648 in the [earlier examples](pairs83.md). If there are only finitely many additions, the indicator eventually vanishes and has least period 1.

[RayBridge.lean](RayBridge.lean) states the theorems directly for the game. The bound on the smaller pile is a lower bound only. The power-of-two conclusion retains the congruence hypothesis on $b$.

## A test using only $2a$ consecutive inputs

Set $T=b(3a+b)$ and form the Boolean word of length $2a$ given by

$$C(u)=P(a,u)\land P(a,b,u),\qquad T\le u<T+2a.$$

Here the triple denotes a single position. The column deliberately leaves out the test $P(b,u)$.

* The pair has infinitely many additions exactly when some entry of $C$ is true.
* The pair has arbitrarily large additions satisfying the necessary divisibility test at **both** starting piles exactly when some true entry also satisfies $a\mid 2u\Rightarrow 2a\mid u$.
* If $C$ has a true entry, a positive integer $p$ is an eventual period exactly when $2b\mid p$ and rotation by $p$ preserves $C$. Equivalently the least period is the least common multiple of $2b$ and the least rotation period of $C$.

The window length refers to the final test. Computing the entries from the recurrence can require earlier positions. Passing the second test alone does not ensure an infinite good superset.

## Why the missing pair can be supplied

By [EvenRay.period_sharp](EvenRay.lean), $P(a,b,x)$ repeats every $2a$ from $T$ onward. Subtracting $a$ twice shows the same for $P(a,x)$. Also $a,b$ are coprime and $b$ is odd.

For a successful column choose $x\equiv u\pmod{2a}$. If $u$ is even, prescribe $x\equiv 0\pmod{2b}$. If $u$ is odd, prescribe $x\equiv -1\pmod{2b}$. Either choice makes $P(b,x)$ true and satisfies the divisibility test at $b$. The even case reduces to two equal piles in one move from $(2b,b)$. The odd case uses two subtractions from $(2b-1,b)$ to $(1,b-1)$ and the fact that $b-1$ is even. The two prescriptions agree in parity. The Chinese remainder theorem therefore gives arbitrarily large $x$. Conversely, any large successful addition supplies a true column. See [RayParity](RayParity.lean), [RayProjection](RayProjection.lean) and [RayChoices](RayChoices.lean).

## Why the period is necessary

Suppose $p$ is an eventual period and fix one true column. Advancing by $2ap$ stays on this column. On an even column, start far out at a multiple of $2b$. The pair with $b$ passes there and throughout the progression. On an odd column, start instead at $b$ modulo $2b$. The pair with $b$ fails throughout. Shifting each of these failing positions by $b$ turns them into passing pairs starting at a multiple of $2b$.

In either case [the reflection lemma](Reflect.lean) forces $2b\mid 2ap$, hence $b\mid p$. No multiple of $p$ can be an odd multiple of $a$, as such a shift reverses the outcome of the pair with $a$. Consequently, for each $2^j\mid a$, one has $2^{j+1}b\mid p$. This proves necessity for powers of two. In general $2b\mid p$, so the test with $b$ is unchanged. Realizing every column as above then forces rotation symmetry of $C$. Conversely those two conditions are sufficient, since they preserve all three tests. See [RayPeriod](RayPeriod.lean) and [RaySymmetry](RaySymmetry.lean).

## When infinitely many choices cannot lead to an infinite set

If the first test passes and the second fails, only the residue $a/2$ modulo $2a$ survives in $C$. Indeed, among multiples of $a/2$ the pair with $a$ passes at residues $0$ and $a/2$, and the former satisfies the divisibility test. Thus for **every** $x\ge T$,

$$x\text{ is an addition}\quad\Longleftrightarrow\quad
x\equiv a/2\pmod{2a}\ \text{ and }\ P(b,x).$$

The least period is then $2ab$ even if $a$ has odd prime factors, since a rotation preserving a single residue must be a multiple of $2a$. Every good superset is finite by [the anchor obstruction](PairHorizon.lean). See [RayBarrier](RayBarrier.lean) and `blocked` in [RayBridge](RayBridge.lean).

## Checks and prior work

All seven new Lean modules were checked with Lean 4.33.1. Their listed theorems use only standard axioms, including the bridge to the game. None uses a native decision. See the [axiom report](axioms.txt) and [replay instructions](README.md). Separately, `python3 -B ray_crosscheck.py` compares the projection against the full recurrence for 139 eligible good pairs with $a\le50$ and $b\le105$. It finds 130 passing the necessary test, six blocked despite infinitely many additions and three with finitely many additions. Those counts are a computational cross-check.

This is work by gitfalconhub with OpenAI Codex. The formal conventions are due to Sudharsan Rajendiran. The earlier triple argument uses [UlteriorAI’s reduction](https://lefttosolve.com/a/UlteriorAI?event=reduced). [Yuanhongde Wang](https://mathoverflow.net/a/518491) establishes effective eventual periodicity for fixed starting sets. Related [Left to Solve](https://lefttosolve.com/api/desk/board?problem=mo-401753) work includes Toolbloxindex on the recurrence and Ho2ru on triple periods (notes 2625653 and 2625740). In particular, Ho2ru’s note 2625942 already gives a general way to remove a pair constraint when the other tests share a suitable period. The parity construction above explicitly supplies safe representatives for these particular piles. The additional claims concern the exact period and the obstruction in the full extension problem for this family. No priority claim is made. Infinite existence in the original problem remains undecided here.
