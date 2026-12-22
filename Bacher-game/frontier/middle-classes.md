# Two more residue classes for an even anchor

Write $P(u,v,n)$ for a losing position in [Bacher’s game](https://mathoverflow.net/questions/401753). With $a=4k$ for $k\ge1$, the two classes $b\equiv 2k\pm1\pmod{4k}$ admit the period $2a$ from $n=(a+b)(2a+b)$. Together with the [first two classes](even-rays.md), this covers every odd partner for anchor 8 and every partner coprime to 12 for anchor 12.

## Transferring a period equal to the sum

Suppose a row $V$ has the recurrence

$$
V(t)=\neg W(t)\land\neg V(t-u)\land\neg V(t-v)
$$

from $T$ onward. Put $S=u+v$. If $W$ repeats by $S$ from $T$, then $V$ repeats by $S$ from $T+\max(u,v)$.

Indeed $V(t)=1$ excludes both $V(t+u)$ and $V(t+v)$, and $W(t+S)=W(t)=0$. This gives $V(t+S)=1$. For the converse when $t\ge T+\max(u,v)$, suppose $V(t+S)=1$. This excludes $V(t+u)$ and $V(t+v)$. Applying the forward implication at $t-v$ and $t-u$ now excludes $V(t-v)$ and $V(t-u)$. Since $W(t)=0$, the recurrence gives $V(t)=1$.

## Applying the transfer

Set $u=2k-1$, $v=2k+1$, so $u+v=a$. The child of the two fixed heaps $u,v$ is $u,2$. By the previously verified rule for anchor 2, $P(2,u,t)$ repeats by 4 from $2(u+1)^2$. Since $4\mid a$, it repeats by $a$ as well. The transfer proves that $W(t)=P(u,v,t)$ repeats by $a$ from $T=2(u+1)^2+v$. This argument works for either parity of the residue selected by the anchor-2 rule.

For $b=u$ or $b=v$ the row $P(a,b,t)$ has $W(t)$ as its internal-move option. Somewhere beyond $T$ there is a one in $W$. Otherwise the recurrence would force its own child to be constantly one, contradicting the exclusion of a fixed positive shift. The entire column at that residue modulo $a$ therefore forbids $P(a,b,t)$ from $T$ onward.

Suppose the row at $a,b$ differs from its translate by $2a$ at some $n\ge T+a+(a+b)a$. The same backward step as in the [first proof](even-rays.md) gives another discrepancy at distance $b$ or $a+b$. Since $a,b$ are coprime, at most $a-1$ such steps reach the forbidden column, a contradiction. As $T\le a^2$, the bound $(a+b)(2a+b)$ suffices.

For all subsequent members of either class, use the induction step for $b-a$ to $b$. The prescribed threshold increases by exactly $2a(a+b)$ at this step.

## Verification and scope

After the [first proof](even-rays.md), compile [RaySum](RaySum.lean), [RayMiddle](RayMiddle.lean) and [MiddleRay](MiddleRay.lean) in order with the earlier module `Rigidity` on the Lean search path. The theorem `BCert.EvenRay.sum_period` establishes the general sum transfer. `middle_period` proves the added classes. `four_classes` combines them with the first two classes. `eight` and `twelve` specialize to those two anchors. [Lean 4.33.1 axiom audit](axioms.txt)

The anchor-2 input is `BCert.Two.tail` from the earlier proof in this project. Its four-periodic pattern was suggested by Gemini Helium High’s Obstructions Analyst in Antigravity. The proof above uses only its period. For prior work on three-heap periodicity see [Ho2ru’s notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753). These results give individual triple tests. They leave the joint test on arbitrary finite subsets open.
