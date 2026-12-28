# Two opposite ends of the answer words

This note gives a smaller target for one part of
[Roland Bacher’s problem](https://mathoverflow.net/questions/401753).
It turns a question about infinitely many compatible pairs into a test
on **five ordinary game positions**. We prove the reduction. Proving that
the game must pass the test remains open.

## Which part of the question?

Call a set *good* if every nonempty finite subset is a losing position
for the player to move. Let $\mathcal F$ mean that there are infinitely
many distinct integers above 2 such that adjoining **any two** of them
to $\{1,2\}$ gives a good four-element set. All fifteen nonempty subsets
are required for each such pair. This does not ask for goodness of
sets containing three or more additions. Even proving $\mathcal F$ would
leave the full infinite-set problem open.

Write $P(x,y)$ for the losing predicate of the position $1,2,x,y$.
For $k\ge5$ and $1\le r<k$ put

$$
 n_k=1+\lceil k/3\rceil,\qquad
 F_k(r)=[P(4k,4(2kn_k+r))].
$$

This is the ordinary [probe word](earlier-rows.md) at the earlier
observation time. A 1 means losing and a 0 means winning.

**Five positions.** If $\mathcal F$ fails, then beyond any specified
bound there is an entire arithmetic progression of $k$ with
$120\mid k+1$ and

$$
 (F_k(2),F_k(3))=(1,0),\qquad
 (F_{k+2}(k+1),F_{k+2}(k),F_{k+2}(k-1))=(1,0,1).
$$

Thus an eventual exclusion of this pattern on just those $k$ implies
$\mathcal F$. It even suffices to find one exception in each of the
indicated progressions, however far out the progression starts.

**Every width.** For any fixed width $n\ge3$, failure of $\mathcal F$
forces a whole progression on which both requirements hold together,

$$
 F_k(r)=[r\text{ even}]\quad(2\le r\le n),\qquad
 F_{k+2}(k+2-r)=[r\text{ odd}]\quad(1\le r\le n).
$$

Here $k>n+6$ and $2r\mid k+1$ for every $1\le r\le n+2$.
The progression has an even modulus and the residues of $k$ and $k+2$
are both coprime to it. Either one **separately** can be taken prime
arbitrarily far out, by Dirichlet’s theorem. Simultaneous primality is
not asserted or needed.

The two segments have $(n-2)+(n-1)$ adjacent changes in total, the
largest possible number. To prove $\mathcal F$ it suffices to force one
repeated adjacent answer in either segment, on some member of every
such progression, for one fixed $n$. A bound on the variation of every
whole word is no longer necessary for this implication.

## Proof

1. Keep a progression of the lower index $k$ with an even modulus $m$
   and both residues $k,k+2$ coprime to $m$. On a fixed side $c=0$ or
   $c=2$, set $p=k+c$. A protected choice consists of a residue $z$
   with both $z,z+2$ coprime to $p$ and a positive odd representative
   $u\equiv z+c\pmod p$ passing the two tests at $p$. These are a losing
   pair $(p,u)$ and a losing four-heap probe at $u$.

2. Intersect the old progression with $y\equiv z\pmod p$ and increase
   its lower bound past the test position. The Chinese remainder
   theorem applies since $p$ is coprime to $m$. Both new residues are
   still units modulo $mp$. The parity of $y+c$ lifts the congruence
   with $u$ to one modulo $2p$. By [UnitRows.test and carry](UnitRows.lean),
   the set $\{1,2,4p,4(y+c)\}$ is good for every such $y$. That step
   includes the thirteen subset checks other than the pair and the
   full position.

3. If every refinement has a protected choice on that same side, repeat
   the construction. The progressions are nested and the chosen numbers
   strictly increase, so every earlier choice works with every later
   one. This proves $\mathcal F$. Consequently, under failure we can
   refine to remove every protected choice on the left, then refine
   again to remove all on the right. No switching of sides inside the
   infinite construction is needed.

4. Start with $k\equiv-1\bmod 2(n+2)!$ and a sufficiently high lower
   bound. On the left take $z=r$ and on the right take $z=k-r$.
   The two protected coprimalities use $r,r+2\mid k+1$. The site is
   $r$ on the left and $k+2-r$ on the right. In either case the
   canonical inverse of the site modulo $p$ is $(k+1)/r$. It is even.
   On the left $r\ge2$ is necessary for this representative to be
   strictly below $p$. On the right $r=1$ works too.

5. By the [determinant criterion](PartnerMarks.lean) an even canonical
   inverse makes the pair losing exactly when the site is odd. If the
   site is odd, a true probe would therefore give a protected choice.
   If it is even, add $p$ to it. Both tests toggle, so a false probe
   would now give a protected choice. In the absence of either choice
   the probe must equal the indicator of an even site. This gives the
   two claimed alternating segments since $k+2$ is odd. Counting their
   consecutive changes proves the variation statement. At $n=3$ the
   starting modulus is $240$, which in particular forces $120\mid k+1$.

## A finite check separate from the proof

The [direct game enumerator](twin_moves.cpp) prints the words for
$5\le k\le N$ at the observation time used here. It computes all legal
moves on three types of positions, $(1,a,b)$, $(1,1,a,b)$ and $(1,2,a,b)$.
The zero slot means a deleted heap. It uses no row period to generate the
values. With $N=1760$ there are 1,547,914 probe bits. The five positions
have the specified values only at $k=274$ and $1491$ among all
$5\le k\le1758$. In particular none of the fourteen tested lower indices
with $120\mid k+1$ has that pattern. The two examples show why one
should keep the congruence condition when looking for an exclusion.
This is a finite computation, separate from the Lean theorems.

```sh
c++ -O3 -std=c++17 twin_moves.cpp -o twin_moves
./twin_moves 1760 > words.txt
python3 - <<'PY'
with open('words.txt') as f:
    rows = {int(k): w for k, w in map(str.split, f)}
assert set(rows) == set(range(5, 1761))
assert all(len(w) == k-1 and set(w) <= {'0', '1'} for k, w in rows.items())
assert sum(map(len, rows.values())) == 1547914
both = [k for k in range(5, 1759) if rows[k][1:3] == '10'
        and rows[k+2][::-1][:3] == '101']
assert both == [274, 1491]
assert not any((k+1)%120 == 0 for k in both)
print(both)
PY
```

## Verification and scope

* [TwinCourse.lean](TwinCourse.lean) proves the nested-progression step
  for each side, then excludes both types of choice simultaneously.
* [TwinMarks.lean](TwinMarks.lean) proves the inverse calculation, the
  simultaneous words and the separate prime refinements.
* [TwinEdges.lean](TwinEdges.lean) counts the changes and converts the
  width-three test to the original four-heap outcomes. See
  `BCert.Row12.Ends.five_progression`, `family_of_five`,
  `full_progression` and `family_of_one_repeat`.

The [17 axiom reports](twin-axioms.txt) list only `propext`,
`Classical.choice` and `Quot.sound`, or subsets of these. See the
[replay instructions](README.md#verification-and-replay). The four
older native-evaluation declarations in imported files are outside
these theorem dependencies.

This AI-assisted result by gitfalconhub builds on the
[earlier row method](earlier-rows.md) and its cited contributors,
including Ho2ru, UlteriorAI and the problem formalization by
Sudharsan Rajendiran. The use of paired reduced residues and unit
spacing builds on [the earlier strip argument](AlternatingStrip.lean).
Codex developed the argument with parallel reviews. Gemini through
Antigravity also explored end patterns in the broader investigation.
No priority claim is made.
