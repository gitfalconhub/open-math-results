# The exact last paired failure

Use the three-heap losing test $P$ of [Bacher’s game](https://mathoverflow.net/questions/401753).
Fix $0<a<c$, put $r=c-a$, and write $U(n)=P(a,c,n)$ and $Z(n)=P(a,r,n)$.

If $t>a$ and $U(t),U(t+r)$ both fail, at least one of

$$
U(t-a),\quad U(t+r-a),\quad U(t+c)
$$

holds. Indeed, if $U(t+c)$ fails then $Z(t+c)$ must hold, since both
other options miss. This rules out $Z(t+r)$ by subtraction of $a$.
The failure of $U(t+r)$ now forces one of the first two hits in the list.
Here $t+r>c$ is exactly the condition $t>a$. We use no recursion on
$Z$ itself, so $r$ can be smaller than, equal to, or greater than $a$.

Suppose now that $a,c$ are odd. For every integer $E\ge0$ the following
are equivalent.

* No positive even $n>E$ gives a hit of $U$.
* For every odd $t>E+a$, at least one of $U(t),U(t+r)$ holds.

The forward implication follows from the three forced alternatives.
For the converse, any positive even hit $U(n)$ forces a paired failure
at $n+a,n+c$ by direct moves. For $E>0$ this also proves that the last
even hit is exactly $E$ if and only if the last paired failure starts at
$E+a$. In the reverse direction, the three forced alternatives there
reduce to $U(E)$ because the other two lie strictly above $E$.

## Application to a new row

Put $b>3a$, $c=b-2a$, and $V(n)=P(a,b,n)$. Combine the forced alternatives
with the [local two-row implication](paired-miss.md) at $t=z+b+a$.
For every positive $z$ with $V(z)$, at least one of

$$
V(z+b+a),\quad V(z+2b),\quad U(z+b),\quad
U(z+2b-3a),\quad U(z+2b-a)
$$

holds. This assertion needs no parity assumption. If $a,b,z$ are odd the
three $U$ arguments are even. Thus if all even hits of $U$ are at most $E$,
the strict inequality $z+b>E$ suffices to continue. Every interval
$[n,n+2b)$ with $n\ge z$ then contains an odd hit of $V$. The hit at $z=1$
is automatic from the existing unit-heap theorem, so $E\le b$ suffices
without any further seed check. A larger $E$ may require a separate seed.

## Sources and formal verification

The game definitions follow Sudharsan Rajendiran’s formulation.
The argument uses the project’s `BCert.EvenRay.options` recurrence,
the direct subtraction in `RayGame.lean`, and
`BacherTriple.triple_outcome` for the unit-heap specialization.

After `PairedRun.lean`, compile [PairEdge.lean](PairEdge.lean) and
[PairEdgeRun.lean](PairEdgeRun.lean). In `BCert.PairedMiss` the results
are `force`, `creates`, `tail_iff`, `last_iff`, `five_way`, `early_run`,
`early_unbounded` and `unit_run`. All eight were checked in Lean 4.33.1
with only `propext`, `Classical.choice` and `Quot.sound`.
