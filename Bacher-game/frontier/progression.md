# Two additions to {1,2} and an exact complement obstruction

[Roland Bacher](https://mathoverflow.net/questions/401753) asks for an infinite set from which every nonempty finite subset is a loss for the player to move. Call a set with that property good. Here the question is narrower. Can we add infinitely many different integers above 2 so that **any two** of them together with 1 and 2 form a good set? We prove a necessary condition for a negative answer. Both existence questions remain open here.

Write $P$ for the indicator that the displayed heaps form a losing position, so $P(k,r)$ is the ordinary two-heap test. All heap arguments are positive. For positive $x,y$ put

$$
W(x,y)=P(1,2,4x,4y).
$$

Use the existing [four-pile row theorem](first-block.md) and [its proof](paired-rows.md). For each $x$, the function $W(x,y)$ has a unique periodic tail $F_x(y)$, extended to all positive $y$. It is enough to take $4y\ge 8x^2+4x+2$ for agreement. It has

$$
F_x(y+x)=1-F_x(y),\qquad F_x(y+2x)=F_x(y).
$$

The same identities hold for $P(x,y)$ for all $y>0$ by forced subtraction. The pair bit is invariant under common positive scaling. For $x<y$, all 15 nonempty subsets of $\{1,2,4x,4y\}$ are losing exactly when $P(x,y)=W(x,y)=1$. The only step involving triples with both new heaps is the known unit-anchor triple rule after scaling by 1 or 2.

## Conclusion

Suppose there is no infinite set of positive integers $X$ such that $\{1,2,4x,4y\}$ is good for every distinct $x,y\in X$. Then there are a positive integer $D$ and an odd positive integer $M$ with

$$
\boxed{\quad F_{Dk}(Dr)=1-P(k,r)\qquad
       (k\equiv1\bmod 2M,\ k>0,\ r>0).\quad}
$$

The formula covers every residue of $r$ modulo $2k$, including nonunits and the zero class. No primality or density assumption is needed. One may prescribe initial $D_0>0$ and odd $M_0>0$, and obtain $M_0\mid M$, $D=D_0h$ with $h\equiv1\bmod M_0$. The factor $h$ may be even. One may also force $D$ arbitrarily large by enlarging $D_0$ within that progression first.

Consequently, to construct such an infinite family it suffices to refute exact complement on every one of these progressions. A single $k$ and one $r$ with $F_{Dk}(Dr)=P(k,r)$ for each $D,M$ would do. A different sufficient witness is any $k$ and $r$ with $k\nmid r$ and $F_{Dk}(Dr)=F_{Dk}(D(2k-r))$ for $0<r<2k$, since the pair bits at these two arguments are opposite. The two forced paths giving this reflection are checked below.

One can also require $F_{Dk}(2Dk)=0$ for **every** positive $k$, without a congruence condition on $k$. Indeed the earlier [zero-phase theorem](JointTwelve.lean) says that if every integer divides some positive $x$ with $F_x(2x)=1$, there is an infinite family. Hence on failure some $D_0$ has no such multiple. Take that as the initial base in the selection below.

## Proof by two recursive selections

For a base $A>0$ and odd $N>0$ consider candidates $k>0$ with $k\equiv1\bmod 2N$. A hit of specified parity is a positive $r$ of that parity with

$$
P(k,r)=F_{Ak}(Ar)=1.
$$

It suffices to test $1\le r\le 2k$ at each $k$. In particular the zero residue can be represented by $2k$.

**First selection, even hits.** Start at $(A,N)=(D_0,M_0)$. If there is an even hit, select $x=Ak$. Replace the state by

$$
(A',N')=(Ac,Nk),\qquad c\equiv 1\bmod N,\quad c\equiv r\bmod 2k.
$$

This is possible with $c$ arbitrarily large because $N$ is odd and $\gcd(k,N)=1$. Make $Ac>x$ and $4Ac\ge 8x^2+4x+2$. Any future selection has the form $y=Ac\,u$ with $u\equiv1\bmod k$, since all later multipliers and all later candidate indices are 1 modulo $k$. As $c$ is even, $cu\equiv r\bmod 2k$. The pair bit satisfies $P(x,y)=P(k,cu)=P(k,r)=1$. Also $W(x,y)=F_x(y)=F_x(Ar)=1$. Thus each subsequent selection works together with this one, regardless of all further choices. Repeating forever would give the required infinite set. Under the negative hypothesis this process terminates at some state $(B,L)$ with no even hit for any eligible $k$.

**Second selection, odd hits.** Restart at $(A,N)=(B,L)$ and apply exactly the same rule with odd hits only. Now $c$ is odd and hence $c\equiv1\bmod 2N$. Future $u$ satisfies $u\equiv1\bmod 2k$, so the previous congruence proof applies here too. The negative hypothesis again gives a terminal state $(D,M)$, with no odd hit.

The absence of even hits persists throughout the second selection. Indeed $D=Bv$ where $v\equiv1\bmod 2L$ is odd and $L\mid M$. If $(k,r)$ gave an even hit at $(D,M)$, then $(vk,vr)$ would give one at $(B,L)$ by scaling the pair and keeping the four heaps literally unchanged. Here $vk\equiv1\bmod 2L$ and $vr$ is even. This is impossible.

There is therefore no hit of either parity at the last state. Equality of the two bits at any $r$ would either be a hit or give a hit at $r+k$, since both toggle under this shift. This proves the boxed formula.

There is no need for an effective test of the stopping condition for this implication. A state has infinitely many possible $k$. Existence of a terminal state here follows from the assumed absence of an infinite family, with arbitrary choices or the first hit in a fixed ordering when a hit exists.

## Several scales at once

The same argument also constrains the arrangement of the reversed rows.

Suppose the two-addition family does not exist. There are fixed $B>0$ and odd $N>0$ such that $F_{Bk}(2Bk)=0$ for every positive integer $k$, and the following holds for **every finite set $S$ of positive integers $d\equiv1\bmod N$**.

There is one $u\equiv1\bmod 2N$ and one odd multiple $M$ of $N$, both positive, such that

$$
F_{Bdu k}(Bdu r)=1-P(k,r)
\qquad(d\in S,\ k\equiv1\bmod 2M,\ k,r>0).
$$

The numbers $B,N$ are chosen before $S$. The same $u,M$ work for the whole of $S$, but may change when $S$ changes.

To see this, at any first-pass state $(A,N)$ allow replacement of $A$ by $At$ with arbitrary $t>0$ congruent to 1 modulo $N$ **before** choosing $k,r$. This only shrinks the set of possible future terms and keeps all earlier congruences. If a hit is always available somewhere after this replacement, the same infinite construction works. Otherwise one reaches $(B,N)$ such that there is no even hit on any base $Bt$ with $t\equiv1\bmod N$. Begin the first pass with a multiple of the universal zero-exclusion base to retain the unrestricted zero condition.

For the second pass start with $u=1$, $M=N$. Process the elements of $S$ one at a time. For $d\in S$ apply the odd selection to $(Bdu,M)$. It produces a new multiplier $v\equiv1\bmod 2M$ and a new odd modulus $M'$ divisible by $M$. There are no odd hits at $(Bduv,M')$. There are no even hits there either, since $duv\equiv1\bmod N$ and $N\mid M'$. Replace $u$ by $uv$ and $M$ by $M'$. Every earlier exclusion survives this operation by replacing $(k,r)$ with $(vk,vr)$, as in the proof of the first obstruction. This finite induction proves the assertion.

For example, take $C=N^2+1$ and $S=\{C^j:0\le j\le t\}$. Then $C\equiv1\bmod N$ and $C\equiv2\bmod4$. The fixed ratio $C$ supplies arbitrarily long geometric progressions of simultaneous reversal bases $BuC^j$, with one additional factor of two at every step. In particular every sufficiently high exact 2-adic valuation occurs at some reversal base. This is a consequence of the negative hypothesis. It does not assert that such a progression exists unconditionally.

## An infinite sequence and all its finite products

Under the same negative hypothesis there is a further consequence of the simultaneous assertion. Choose $B,N$ as above. Prescribe **any two sequences** of nonnegative integers $e_i,b_i$. There exist strictly increasing positive integers $f_i$ and odd positive multiples $M_i$ of $N$ such that

$$
f_i>b_i,\qquad f_i\equiv1\bmod N,\qquad v_2(f_i)=e_i.
$$

For every index $i$ and every subset $J\subseteq\{0,\ldots,i-1\}$ put

$$
D=B f_i\prod_{j\in J} f_j .
$$

Then $F_{Dk}(Dr)=1-P(k,r)$ for **all** positive $r$ and every positive $k\equiv1\bmod 2M_i$. This covers every nonempty product with distinct indices. One modulus works for all products with a given last index.

Indeed, retain the set $V$ of products of the factors already chosen, starting at $\{1\}$ and including the empty product at every stage. Choose $a$ greater than $b_i$ and every element of $V$, with $a\equiv1\bmod N$ and $v_2(a)=e_i$. For example, multiply $(N^2+1)^{e_i}$ by a sufficiently large odd integer $1+2Nt$. The simultaneous assertion applies to $S=\{pa:p\in V\}$. For its $u,M$ let $f_i=au$ and $M_i=M$. Since $u$ is odd and congruent to 1 modulo $N$, this preserves both the valuation and the required residue. The new products are exactly $pf_i$ for $p\in V$. Enlarge $V$ by these products and continue.

The sequence describes the arithmetic that a negative answer to the two-addition question would require. It supplies no winning strategy for the full game.

## A direct way to check the reflection used above

For $0<r<k$, the moves $(k,r)\to(k-r,r)$ and $(k,k-r)\to(r,k-r)$ lead to the same unordered pair. Thus $P(k,r)=P(k,k-r)$, while $P(k,2k-r)=1-P(k,k-r)$ by the shift. The other half follows by swapping the two arguments of the reflection. No assertion about reflection of the four-heap bit is assumed.

## Credit and scope

The special row reduction uses the project's existing proofs in [Row12Joint.lean](Row12Joint.lean) and [Row12All.lean](Row12All.lean). Relevant prior work includes Ho2ru's overlapping row law in [board note 2625764](https://lefttosolve.com/api/desk/board?problem=mo-401753), [UlteriorAI's anchored triples](https://github.com/lefttosolve2/open-math-agents/pull/157099), [Wang's fixed-seed periodicity](https://mathoverflow.net/a/518491) and [Toolbloxindex's recurrence](https://github.com/Toolbloxindex/solved-problems/tree/a4afd5f93a48ce57c1e39af742b454ec777502fb/results/bacher-subtractive-euclid-maximal-triple). The existing [two-addition criterion](two-new.md) works with a common profinite phase. This argument instead separates the two parities by a growing common scale. The game convention follows Sudharsan Rajendiran’s statement. No priority claim is intended.

The [alternating pattern test](strips.md) gives a consequence using only four-pile positions.

## Lean verification

The files target Lean 4.33.1 with the project’s pinned Mathlib. Build [Progression.lean](Progression.lean) after [JointTwelve.lean](JointTwelve.lean) and [Row12Joint.lean](Row12Joint.lean), then build [InfiniteProducts.lean](InfiniteProducts.lean). The named results in the namespace `BCert.Row12.Progression` depend only on `propext`, `Classical.choice` and `Quot.sound`. The hypothesis `IsPSet L` is the game law on all multisets.

* `Family` is a strictly increasing sequence above 2 with all 15 subset tests passing for any two chosen terms together with the seed. No phase or required growth rate appears in the definition.
* `empty_lattice` gives the two-pass exclusion. Its proof uses a nested sequence of admissible future sets, the Chinese remainder theorem and the existing common-phase equivalence.
* `reversal` compares the actual game bits at every sufficiently late $Dr$.
* `progression` gives the prescribed-base result using the displayed `Reversed` predicate. This predicate compares the original multiset of four heaps, in decreasing display order for the two new heaps, with the original pair. It uses $4D(r+2k(Dk+1))$ as the largest heap. The added term is a multiple of the period, and the earlier `crosses` bound places it in the periodic tail even at $r=1$.
* `obstruction` combines progression reversal with unrestricted exclusion of the aligned representative at every positive multiple of $D$.
* `family_of_no_reversal` gives the sufficient condition. Its number-theoretic premise has not been established.
* `simultaneous` and `towers` prove the finite-set and geometric-progression forms above directly against the same original multiset predicates.
* `finite_products` proves the infinite sequence assertion with arbitrary sequences of lower bounds and exact exponents of two.
