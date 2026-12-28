# Counting changes in a four-pile row

A sufficient test for [Bacher’s game](https://mathoverflow.net/questions/401753). It concerns sets with 1, 2 and **two** additions. The question about all finite subsets of one infinite set remains open.

For an odd index $k>1$ we count two kinds of changes. The first count $V_k$ comes from a four-pile game. The second count $W_k$ comes from the ordinary two-pile game and can be computed by arithmetic alone. If $W_k>V_k$, at least

$$
\left\lceil (W_k-V_k)/2\right\rceil
$$

different residues work in a single period. Each gives a set $\{1,2,4k,4q\}$ whose **every nonempty subset** loses for the player to move. [The finite inequality is proved in Lean](PartnerCount.lean).

For primes $p$ we also show $W_p/p\to 1/3$ using an earlier result on inverses in intervals. This is a written argument. It leaves a concrete sufficient target on the game side. For example, proving $V_p\le 0.30p$ for every sufficiently large prime would imply an infinite sequence compatible in pairs with 1 and 2. We have no such upper bound yet.

## The two counts

Write P for a position losing for the player to move and identify true with 1. Take $q_r=2k(k+1)+r$. For every $r>0$ put

$$
F_k(r)=[(1,2,4k,4q_r)\text{ is P}],\qquad
D_k(r)=[(k,r)\text{ is P}].
$$

Use only the sites $1\le r<k$ for the two counts.

* $V_k$ counts adjacent changes in $F_k(1),\ldots,F_k(k-1)$.
* Mark $r$ if it is coprime to $k$ and $D_k(r)=r\bmod 2$. In increasing order of the marked $r$, write down $1-(r\bmod 2)$. The number of adjacent changes in this shorter word is $W_k$.

Neither count includes a wraparound edge. A list with at most one entry has zero changes.

## Why the gap produces choices

For any positive $i$, the [joint test](UnitRows.lean) says that $\{1,2,4k,4q_i\}$ is good exactly when $D_k(i)=F_k(i)=1$. Both bits flip when the index increases by $k$. See [toggle](PartnerMarks.lean). At each marked site where $F_k(r)$ **differs** from the prescribed bit $1-(r\bmod 2)$, use

$$
i=\begin{cases}r& r\text{ odd},\\r+k& r\text{ even}.\end{cases}
$$

At an odd discrepancy both bits already equal 1. At an even discrepancy both equal 0, so both become 1 after the shift. In either case $i$ is odd, coprime to $k$ and between 1 and $2k-1$. Distinct source sites give different residues modulo $2k$ because $i\bmod k=r$. Thus $q_i$ is a [late partner](partners.md).

Restricting the actual row to the marked sites costs at most $V_k$ changes. Each edit needed to make that restricted word agree with the prescribed word can create at most two changes. If $h$ sites disagree, then

$$
W_k\le V_k+2h.
$$

The Lean statement [many](PartnerCount.lean) returns a list without repetitions, the inequality and the full subset test for every entry. The [variation lemmas](PartnerVariation.lean) also prove the following statements.

1. If $V_p<W_p$ holds at every sufficiently large prime, there is an infinite increasing sequence of primes for which every pair $p,q$ gives a good set $\{1,2,4p,4q\}$.
2. For an infinite family compatible in pairs it suffices to have an arbitrarily large odd $k$ passing the test in each reduced class of every odd modulus. Here the indices need not be prime.

These use the earlier [common-partner argument](partners-proof.md).

## Why one third appears

Here and below $p$ tends to infinity through odd primes. For $0<r<p$ let $a$ be the inverse of $r$ modulo $p$ in $[1,p-1]$. A site is marked exactly when $a$ is even. Indeed the [determinant certificate](PartnerMarks.lean) gives $ar=bp+1$ with $a\le p$ and with exactly this parity test. The equation rules out $a=0,p$.

Put $N=(p-1)/2$ and let $\mathcal N$ be the set of multiplicative inverses modulo $p$ of $1,\ldots,N$. Marking $r$ means $2r\in\mathcal N$ modulo $p$, since in this case $a=2v$ for some $1\le v\le N$.

Fix a positive length $m$. For each nonempty subset $S$ of the offsets $0,\ldots,m-1$, apply [Gonek, Krishnaswami and Sondhi, Lemma 1, p. 317](https://www.impan.pl/shop/publication/transaction/download/product/82535#page=3) with starting variable $x=2r$, shifts $2j$ for $j\in S$ and interval $(0,N]$. For all sufficiently large $p$ the shifts are distinct modulo $p$ and $|S|\le N$. Doubling permutes the residue classes. Restricting to $1\le r\le p-m$ drops at most $m$ starts. Thus the number of starts marked at all offsets in $S$ is

$$
p(N/p)^{|S|}+O_m\big(\sqrt p\,(\log p)^{|S|}+1\big).
$$

For $S$ empty there are exactly $p-m$ starts. By inclusion and exclusion, any specified pattern of $m$ marks and nonmarks occurs $p/2^m+o_m(p)$ times for fixed $m$.

A change in the prescribed word occurs exactly when two successive marks have an odd gap. For a fixed positive odd gap $d$, the required pattern consists of a mark, $d-1$ nonmarks and a mark. Its limiting count divided by $p$ is $2^{-d-1}$. The gaps longer than a fixed $T$ number at most $p/T$ because the sum of all successive gaps is at most $p$. First taking $p$ large at fixed $T$, then taking $T$ large, gives

$$
\lim_{p\to\infty}\frac{W_p}{p}
=\sum_{j\ge0}2^{-2j-2}=\frac13 .
$$

This step uses the published estimate in [Acta Arithmetica 102 (2002), 315–322](https://doi.org/10.4064/aa102-4-3). See also [Cobeli, Gonek and Zaharescu (2003)](https://doi.org/10.1016/S0022-314X%2803%2900059-3) for the broader pattern problem. No randomness of the game outcomes has been assumed.

In particular, a bound $V_p\le(1/3-\varepsilon)p$ for some fixed $\varepsilon>0$ for all sufficiently large primes would force at least $\varepsilon p/4$ working residues for each sufficiently large prime, by using $W_p/p>1/3-\varepsilon/2$. Conversely, failure of the two-addition family would give a reduced odd progression with $V_p\ge W_p$ at every prime in it, by [emptyCourse](Partners.lean). The upper bound for the actual game row is the missing step.

## A second, local test

There is a separate written shortcut that only examines neighboring pairs. Let $A_k$ count adjacent pairs of marks in the original row. Let $B_k$ count starts $1\le r<k-1$ where $F_k(r)=1-(r\bmod 2)$ and $F_k(r+1)=r\bmod 2$. Each adjacent pair of marks either contributes to $B_k$ or contains a discrepancy. A discrepancy touches at most two pairs. So $A_k\le B_k+2h$. The same lemma with two shifts gives $A_p/p\to 1/4$. An eventual upper bound on $B_p/p$ strictly below $1/4$ by a fixed margin would also suffice. This local estimate has not been proved for the game.

[Following the moves that cause a change](interruptions.md) gives necessary conditions on both types of neighboring pairs.

## Reproduction and evidence

[Replay the Lean files](README.md#verification-and-replay) and compare the [axiom report](variation-axioms.txt). All eleven reported statements use only standard Lean axioms. The prime limit, local shortcut and numerical observations are separate from the Lean proof.

Using the two sample files generated by the [independent implementations](partners.md#reproduce-the-results), run the following in the same shell and directory.

~~~sh
python3 -B variation.py "$tmp/moves.txt" "$tmp/rows.txt"
~~~

[The checker](variation.py) compares the tables and checks the marked sets, both bounds and the exact list of lifted successes against the direct two-bit test at all odd indices from 3 through 499. For these finite tests there are 94 odd primes. Both sufficient tests pass at 89 of them, including all **84 primes from 37 through 499**. Both tests are inconclusive at $3,5,7,19,31$. The earlier reflected test succeeds at the last four.

At $p=499$, $W=160$ and $V=43$. The inequality guarantees 59 successful residues. Direct counting gives 135. The largest $V_p/p$ over the 84-prime interval is $20/107$. These are [finite data](variation-results.txt) and give no asymptotic upper bound.

This is an AI-assisted extension by gitfalconhub of the [paired rows](paired-rows.md) and [partners](partners.md) work. The earlier notes record the game results of Ho2ru and the source of the unit-anchor law. The estimate for inverses is due to prior work cited above. No priority claim is made.
