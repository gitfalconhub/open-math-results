# Two unordered anchors and a uniform continuation bound

For [Bacher’s game](https://mathoverflow.net/questions/401753), write
$U(n)=P(a,c,n)$ for the losing test on the three-heap multiset.
Let $a,c,x$ be **any positive integers**. If $U(x+a)$ and $U(x+c)$
both fail, at least one of

$$
U(x),\qquad U(x+|c-a|),\qquad U(x+a+c)
$$

holds. When $a<c$, this is the [ordered argument](edge.md) at $t=x+a$.
When $c<a$, interchange the two fixed heaps. For $a=c$, the two options
from $(a,a,x+a)$ are to reach $(a,a,x)$ or to delete an equal heap and
reach $(a,x+a)$. If $U(x)$ and $U(x+a)$ both fail, the pair $(a,x+a)$
must be a loss. Adding another $a$ to its second heap reverses that pair
outcome. Both options from $(a,a,x+2a)$ now fail, so $U(x+2a)$ holds.

If both anchors are odd, absence of even hits above any $E\ge0$ is
equivalent to the condition

$$
U(x+a)\quad\text{or}\quad U(x+c)
\qquad\text{for every even } x>E.
$$

All three arguments in the first display are even and exceed $E$ when
$x$ is even and exceeds $E$. For the converse, an even hit at $x$ stops
both odd shifts by direct moves.

## All second heaps above twice the first

Take $b>2a$ and $c=b-2a$. Let $V(n)=P(a,b,n)$. By the
[paired-miss lemma](paired-miss.md), whenever $V(z)$ holds with $z>0$ and
neither $V(z+b+a)$ nor $V(z+2b)$ holds, both earlier-row shifts fail
at the base $x=z+b$. Thus at least one of

$$
U(z+b),\qquad U(z+b+|b-3a|),\qquad U(z+2b-a)
$$

holds. The middle argument is $z+3a$ for $2a<b\le3a$ and $z+2b-3a$
for $b\ge3a$. The two formulas coincide at the endpoint.

For odd $a,b,z$, if $V(z)$ holds and all even hits of $U$ are at most
$E<z+b$, both forward jumps cannot fail. Repeating this gives an odd
hit in **every interval** $[n,n+2b)$ with $n\ge z$.
When $E\le b$ the starting hit at $z=1$ follows from the existing
unit-heap theorem.

In particular **for every positive odd $a$ and $b=2a+1$**, every
interval of $2b$ consecutive positive integers contains an odd hit
of $V$. Here $c=1$, and the unit-heap theorem excludes every positive
even hit of $U$, so $E=0$ suffices. This gives bounded gaps among odd
hits. The [odd-anchor theorem](odd-anchors.md) also gives all sufficiently large odd hits for this particular row. Higher rows remain conditional.

## Sources and formal verification

The multiset convention follows Sudharsan Rajendiran’s formulation.
The ordered argument uses the three-option game recurrence in
`BCert.EvenRay.options`. The equal-anchor proof uses the legal move
enumeration in `WordMoves.lean` and `PairWindow.subtract`. The unit-heap
applications use `BacherTriple.triple_outcome`.

After `PairEdgeRun.lean` compile [PairSymmetric.lean](PairSymmetric.lean)
and [PairAllRun.lean](PairAllRun.lean). In `BCert.PairedMiss` the general
statements are `symmetric`, `odd_shift`, `shift_iff`, `all_five`,
`low_five`, `all_run`, `all_unbounded`, `all_unit` and `first_run`.
