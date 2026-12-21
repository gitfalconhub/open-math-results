# One bound for all dilations of a finite starting set

Let $A$ be a finite set of positive integers, and let $d$ be any positive integer. The scaled set is $dA=\{da:a\in A\}$. Test whether adjoining a fresh $x$ preserves the property that every nonempty subset is a loss for the player to move in [Bacher’s game](https://mathoverflow.net/questions/401753). We allow $x$ in **any** residue class modulo $d$.

Choose integers $B,h\ge0$ so that every element of $A$ is at most $B$ and their sum is at most $h$. Define

$$
 W=2^B,\qquad C=\operatorname{lcm}(1,\ldots,W),\qquad P_i=C^i,
$$

$$
 N_0=1,\qquad N_{i+1}=N_i+WP_i,\qquad T=\max(B+1,N_h).
$$

**The full admission test at $x$ has the same answer at $x+dP_h$ whenever $x\ge dT$.** These constants work simultaneously for every such $A$ and every $d$. The threshold and the period grow at most linearly in the scale with $B,h$ fixed. The explicit constants are very large. They are sufficient bounds, with no claim of minimality.

The test admits arbitrarily large individual additions exactly when there is one successful choice in the half-open interval

$$
 [dT,\ d(T+P_h)).
$$

An empty window forces **every** good superset of $dA$ to lie below $dT$, without restricting the other members to multiples of $d$. A nonempty window by itself does not supply simultaneous additions. See [DilationTest](DilationTest.lean).

## Why the windows stay small under scaling

For a multiset $S$ of original piles, record the outcome of the position consisting of the scaled piles $dS$ and a new pile $dn+r$. Keep $d$ and $r\ge0$ fixed while varying $n$. The initial bits can depend on both values. In particular the off-multiple cases need not agree with unscaled outcomes.

For $n>B$, the new pile is larger than every scaled pile. A move internal to the core produces $dS'$ for an ordinary move $S\to S'$, reducing the **unscaled** sum. A move involving the new pile replaces $n$ by $n-a$ for $a\in S$. The game position is P exactly when both of the following hold.

1. Every internal child is N at column $n$.
2. Every indicated earlier column $n-a$ of this same row is N.

These are exactly the assertions of [UniformStep](UniformStep.lean). The crucial memory length in the variable $n$ is $B$, even though the actual largest pile in the core can be $dB$.

## Common periods by induction

At sum zero the extra pile is the only pile and loses. Suppose every lower-sum row repeats by $P_i$ from $N_i$ on. The first condition above is then periodic with that same shift.

Look at the $B$-bit windows starting at $N_i+jP_i$ for $j=0,\ldots,W$. Two agree, say at indices $u<v$. These windows start in the same phase of the lower rows. All subsequent bits agree by the recurrence, since the first bit to be computed after a window is at least $N_i+B>B$. Thus a period $P_i(v-u)$ works from $N_i+uP_i$. Since $1\le v-u\le W$, this period divides $P_iC$. We reach the repeated regime no later than $N_i+WP_i$. The collision can be different for each $d,r$ and each core. The two resulting bounds are common to all of them.

This is [UniformMemory](UniformMemory.lean) and the theorem `BCert.Uniform.row` in [Dilation](Dilation.lean). All submultisets obey the same bounds. For a fresh addition, the old subsets do not change and the subsets containing the new value are exactly the new pile and a sublist of the old set. Writing $x=d\lfloor x/d\rfloor+(x\bmod d)$ therefore proves `uniform_dilation` and `window` for the full subset test. The [axiom report](axioms.txt) lists only the standard Lean dependencies for these theorems.

## A consequence for larger prime factors

If every prime factor of $Q>0$ exceeds $2^B$, then $Q$ is coprime to $P_h$. Fix the remainder $r$ of the new pile modulo $d$. Given one sufficiently large success $x=dn+r$, we can prescribe **any** residue for the new quotient modulo $Q$ and obtain arbitrarily large successes with the same remainder $r$. This holds even if $d$ and $Q$ have common factors. The Chinese remainder theorem combines the desired class with the known successful class modulo $P_h$.

More precisely, each complete block of $P_hQ$ consecutive quotients beyond the threshold contains the same number of successes in each class modulo $Q$. Each successful phase modulo $P_h$ contributes exactly one to each class. See [DilationCRT](DilationCRT.lean) and [DilationCounts](DilationCounts.lean).

## Sources and scope

The fixed-pile recurrence appears in [Toolbloxindex’s proof](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and [Yuanhongde Wang’s answer](https://mathoverflow.net/a/518491). Ho2ru’s [board notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753) give period estimates for triples and split scaled triples by the residue of the extra pile. The argument here combines this residue splitting with the finite-window method, keeping one upper bound across sizes, shapes of bounded width and sum, and dilations. It is a partial result on the unrestricted problem. [Lean replay](README.md#verification-and-replay)
