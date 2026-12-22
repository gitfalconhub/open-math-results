# A common period along two residue classes

In [Bacher’s subtractive Euclidean game](https://mathoverflow.net/questions/401753), let $P(a,b,n)$ mean that the player to move loses on the three heaps $a,b,n$. Equal heaps are allowed.

**Theorem.** If $a\ge 2$ is even, $b>0$ and $b\equiv 1$ or $-1\pmod a$, then

$$
P(a,b,n+2a)\iff P(a,b,n)\qquad\text{for every }n\ge b(3a+b).
$$

The period is independent of $b$ along these two classes. Both $2a$ and $b(3a+b)$ are sufficient bounds. The theorem leaves the least period and earliest onset undetermined. It applies to every odd $b$ when $a$ is 2, 4 or 6 and $b$ is coprime to $a$. For other even anchors there can be further coprime classes.

## Proof

Write $V(n)=P(a,b,n)$. First take $b=1$. The one-anchor triple classification reduces $V(n)$ to the conjunction of even $n$ and the two-heap losing bit for $a,n$. Two forced subtractions give period $2a$.

For $b=a-1$, the move on the two fixed heaps gives $P(1,b,n)$, true precisely at odd $n$. Thus $V$ vanishes at odd $n\ge a+1$. At even $n\ge a+1+b$, subtracting $b$ leads to one of those zeros. Only the shift by $a$ remains, so $V(n)=\neg V(n-a)$ there. Applying this twice forward gives the period.

Now assume $b>a$, and let $W(n)=P(a,b-a,n)$. By induction $W$ has period $2a$ from $T=(b-a)(3a+b-a)>b$. All three distinct move types give the recurrence

$$
V(n) = \neg W(n)\land\neg V(n-b)\land\neg V(n-a)\qquad(n\ge T).
$$

The child row $W$ has a one somewhere beyond $T$. Otherwise its own recurrence would force the child from the two smaller fixed heaps to be constantly one on a tail. This is impossible because subtracting a fixed positive heap from the large heap rules out simultaneous ones at that distance. In particular $W(t)$ excludes $W(t+a)$.

There is $t\ge T$ with $W(t)=1$ and $W(t+b)=0$. Otherwise a one would propagate through $a$ shifts by $b$. Since $b$ is odd, $t+ab$ and $t+a$ are congruent modulo $2a$, contradicting the exclusion. Put $c=t+b$. At any $n\ge T+b$ with $n\equiv c\pmod{2a}$ we have $W(n)=0$ and $W(n-b)=1$, hence $V(n-b)=0$. The recurrence on this residue therefore simplifies to $V(n)=\neg V(n-a)$.

Call $n$ a discrepancy if $V(n)\ne V(n+2a)$. On the residue $c$ a one forces a one at the next step of length $2a$, because $V(n+a)=0$. At most one discrepancy can occur there. On the other residue above $c\bmod a$, a discrepancy at $n$ forces one at $n+a$ on the first residue. Consequently any two discrepancies in this column beyond $T+b$ have distance at most $a$.

For the backward implication, put $G(n)=\neg W(n)\land\neg V(n-b)$. Suppose $n\ge T+a$, and neither $n-b$ nor $n-a-b$ is a discrepancy. Periodicity of $W$ gives $G(n)=G(n+2a)$ and $G(n-a)=G(n+a)$. If the second pair vanishes then $V(n-a)=V(n+a)=0$, forcing equality at $n,n+2a$. If the second pair is true then $V(n+a)=\neg V(n)$, and the same equality follows using $V(n)\Rightarrow G(n)$. Thus a discrepancy has an earlier discrepancy at distance $b$ or $a+b$.

Starting at $n\ge T+2a(a+b)$, each backward step changes the column modulo $a$ by $-b$. Since $a,b$ are coprime, we reach column $c$ in at most $a-1$ steps and return there after another $a$ steps. All visited indices are at least $T+a+b$. The two visits are separated by at least $ab>a$, a contradiction. The resulting bound is

$$
T+2a(a+b)=b(3a+b).
$$

## Verification

Compile [RayGap](RayGap.lean), [RayVisit](RayVisit.lean), [RayGame](RayGame.lean) and [EvenRay](EvenRay.lean) in order with the existing modules `Rows`, `PairWindow` and `BacherTriple` available. The end-to-end theorem is `BCert.EvenRay.period_sharp`. The corollary `BCert.EvenRay.period` uses the weaker onset $3(a+b)^2$. [Lean 4.33.1 axiom audit](axioms.txt)

The induction step `BCert.EvenRay.next_row` also applies when any other odd coprime $b>a$ has a child row with the required period. Applying it to more residue classes requires a separate starting theorem.

The proof develops the separate written even-anchor argument in this project. The three-move enumeration comes from the anchor-four module `BCert.FourTail.options`. For earlier work, see [UlteriorAI’s one-anchor reduction](https://github.com/lefttosolve2/open-math-agents/pull/157099), [Toolbloxindex’s fixed-core proof](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md), [Yuanhongde Wang’s answer](https://mathoverflow.net/a/518491), and [Ho2ru’s board notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753) on triple periods. This result concerns individual triple outcomes. Bacher’s infinite-set question remains separate.
