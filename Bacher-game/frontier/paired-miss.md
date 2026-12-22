# A two-row test for continued odd hits

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), write
$P(a,b,n)$ when the multiset of three heaps is a loss for the player to
move. Fix $0<a$ and $2a<b$. Use the three rows

$$
V(n)=P(a,b,n),\quad W(n)=P(a,b-a,n),\quad U(n)=P(a,b-2a,n).
$$

## Local implication

For every positive $z$ with $V(z)$, put $t=z+b+a$. If both $V(t)$ and
$V(z+2b)$ fail, then $W(t)$ holds and both $U(t)$ and $U(z+2b-2a)$ fail.

The proof starts with two direct legal moves. Both $V(z+a)$ and $V(z+b)$
fail because the added heap can be reduced back to $z$. This works even
when $z+a\le b$, including equality.

At $t>b$, the three options in row $V$ leave $W(t)$ as the only possible
loss. This forces $U(t)$ and $W(z+b)$ to fail. Also $W(z+2b)$ fails
since subtracting $b-a$ from $z+2b$ reaches $t$.

Suppose $U(m)$ holds where $m=z+2b-2a$. Then $U(m+a)$ and $W(m)$ fail
by subtraction. At $m+a$ in row $W$, the third option is $W(z+b)$,
which also fails. Thus $W(m+a)$ holds, ruling out $V(z+2b-a)$.
Now all three options from $V(z+2b)$ fail, a contradiction.

## Continued hits

Suppose $a,b$ are odd. For each odd $n\ge N$, require at least one of
$U(n)$ and $U(n+b-3a)$ to hold. The Lean definition uses natural-number
subtraction after addition. From an odd hit $V(z)$ with $z+b+a\ge N$
one can always reach another odd hit by increasing the argument by either
$a+b$ or $2b$. Consequently every interval $[x,x+2b)$ with $x\ge z$
contains an odd hit in row $V$.

For $a=3$ and $b=6k+1\ge7$ the earlier row has second heap $b-6$.
Its two tests are at $n$ and $n+b-9$. For $b=7$ they are at $n$ and
$n-2$, with both arguments positive on the relevant range.
The criterion still requires a successful seed and coverage on the earlier
row. It supplies no proof of their existence for all $b$.

## Verification and sources

The multiset convention follows Sudharsan Rajendiran’s formulation of
Bacher’s problem. The three-option recurrence is the project’s
`BCert.EvenRay.options` in `RayGame.lean`, whose direct-move argument
also underlies the first subtraction.

After `RayGame.lean`, compile [PairedMiss.lean](PairedMiss.lean) and
[PairedRun.lean](PairedRun.lean) in that order. The statements are
`BCert.PairedMiss.paired_miss`, `step`, `bounded_gaps` and `unbounded`.
