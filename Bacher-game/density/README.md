# How often can one number extend a set in Bacher’s game?

A written mathematical argument with a [small independent checker](check.py). The [least pair period](../frontier/Reflect.lean) is verified in Lean. The density estimates remain written proofs. See also [translated intervals](intervals.md) and [higher moments](moments.md).

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), a player chooses two piles and subtracts the smaller from the larger exactly once. If they are equal the player removes one copy. The player with a single pile loses. Write P for a loss with optimal play for the player to move. A set is **good** if every nonempty finite subset is P. A **pair-compatible** set only requires this for distinct pairs.

For any nonempty finite set $A$ of positive integers, let $n=|A|$ and $L=\operatorname{lcm}(A)$. Write $B(A)$ for the positive integers $y$ passing every pair test $(x,y)$ with $x\in A$. Write $E(A)$ for the positive integers outside $A$ such that $A\cup\{y\}$ is good. Then $E(A)\subseteq B(A)$. Densities below are natural densities. The pair tests are periodic, and $E(A)$ is eventually periodic by the [fixed-seed argument](https://mathoverflow.net/a/518491).

## Results and dependencies

1. The least period of $B(A)$ is exactly $2L$. If $E(A)$ is infinite, every eventual period $M$ of $E(A)$ satisfies $2L\mid 3M$.
2. For any $x>2M$, where $M$ is an eventual period of $E(A)$, the density of $E(A\cup\{x\})$ is at most $4/5$ of the density of $E(A)$. A more precise estimate below approaches one half as $x/M$ grows.
3. Every pair-compatible set occupies an arbitrarily small fraction of all residue classes for suitable moduli. In particular its upper Buck density is zero and its closure in the profinite integers has Haar measure zero.
4. For every pair-compatible $A$, the density of $B(A)$ is at most $C/n$ with one absolute constant $C$. Thus the density of $E(A)$ is at most $C/n$ for **every** starting set, since a bad set admits no additions. We also obtain a bound $O((1+\log n)^6/n)$ for $B(A)$ without any compatibility assumption.

The first three statements and the logarithmic estimate use elementary arithmetic. The $C/n$ estimate additionally uses a power saving for the size of pair-compatible sets in an initial interval, as detailed below. None of these estimates rules out an infinite set. Even a very sparse sequence can satisfy all pair tests.

## Pair signs and their averages on residue classes

Let $F_x(y)=1$ for P and $-1$ otherwise. The two-pile game is forced. Subtracting $x$ from $y+x$ shows $F_x(y+x)=-F_x(y)$ for $y\ge 1$. Hence $F_x$ extends to a $2x$-periodic function on the integers with $F_x(0)=1$. Scaling both coordinates by the same positive integer preserves the sign, also for this extension.

For odd $y$ coprime to $x$, let $u$ be its inverse in $[1,2x]$ modulo $2x$. The sign is
$$
 F_x(y)=(-1)^x
 \begin{cases}
  1&u\le x,\\
  -1&u>x.
 \end{cases}
$$
Indeed choose positive $y$ in its class. The [determinant criterion](https://github.com/gitfalconhub/open-math-results/blob/acea04128092d76451767ef47adebc1558212f04/Bacher-game/next/PairWindow.lean) gives $1\le a\le x$, $0\le b<y$ with $ay-bx=1$. For $y$ odd, the P condition is $b\equiv x\pmod 2$. For even $x$ this is the stated criterion directly. For odd $x$ the determinant forces $a,b$ to have opposite parity and the criterion requires even $a$. Then $u=a+(b\bmod 2)x$, proving the formula including $x=1$. The determinant and inverse ideas occur in [sunidhiashtekar’s pair work](https://github.com/lefttosolve2/open-math-agents/pull/223090) and Ho2ru’s [Left to Solve note 2625942](https://lefttosolve.com/api/desk/board?problem=mo-401753).

For $H,d>0$ and an integer $r$, set
$$
 T(d,H,r)=\sum_{j=0}^{d-1} F_{dH}(r+2Hj),\qquad
 w(d)=\begin{cases}
 0&d\ \mathrm{even},\\
 3^{\omega(d)}/d&d\ \mathrm{odd},
 \end{cases}
$$
where $\omega$ counts distinct prime divisors and $\omega(1)=0$.

**Class estimate.** Given any $m,x>0$, the mean of $F_x$ on any one residue class modulo $m$ has absolute value at most $w(d)$ for $d=2x/\gcd(2x,m)$. In particular $w(d)\le 3/5$ unless $d=1$ or $3$.

To see how the class arises, the allowed residues modulo $2x$ form one coset of the subgroup of multiples of $\gcd(2x,m)$, with $d$ equally frequent values. For even $d$, translating by $x$ pairs opposite signs. For odd $d$, write $x=dH$, so the desired mean is $T(d,H,r)/d$. We will show $|T(d,H,r)|\le 3^{\omega(d)}$.

### Exact formula for one prime power

Let $p$ be an odd prime and $q=p^k$ with $k\ge 1$. If $p\nmid H$, then
$$
 T(q,H,r)=F_H(p^{1-k}r)+F_H(p^{-k}r)-F_H(pr),
$$
where negative powers denote inverses modulo $2H$. If $p\mid H$ but $p\nmid r$, then $T(q,H,r)=F_H(r)$.

We may first cancel $t=\gcd(H,r)$ from $H,r$ by scaling. The formulas survive cancellation, since multiplying by any inverse modulo $2H$ reduces to multiplying by an inverse modulo $2H/t$. In the second case $p\mid H/t$ still holds. If the reduced residue is even then the reduced $H$ is odd. Add $qH$ in these reduced variables to the residue to make it odd. This reverses every sign on the left. It also reverses every sign on the right since each multiplier is odd. Hence it suffices to prove the formulas with $r$ a unit modulo $2H$.

For any odd $N$ and $1\le v\le 2H$, consider the $N$ lifts of $v$ to $[1,2HN]$. The number $\le HN$ minus the number $> HN$ is $1$ if $v\le H$ and $-1$ otherwise, by comparing the middle lift with $HN$. The prefactor $(-1)^{HN}$ in the sign formula equals $(-1)^H$.

If $p\mid H$, all lifts of $r$ are units. Inversion permutes them onto the lifts of $r^{-1}$, proving the second formula. Suppose $p\nmid H$. Group the $q$ lifts $y$ by $\gcd(y,q)=p^j$ for $0\le j\le k$. After dividing by $p^j$, the resulting residues run once through the unit lifts of $r_j=p^{-j}r\bmod 2H$ to modulus $2H p^{k-j}$. The determinant formula can now be applied to each such lift.

For $j<k$, their inverses are all lifts of $r_j^{-1}$ except those divisible by $p$. The total sign sum on the full list of inverse residues, using the two halves, is $F_H(r_j)$. Dividing the omitted inverse residues by $p$ gives the $p^{k-j-1}$ lifts of $(p r_j)^{-1}$, preserving which half they belong to. The omitted sign sum is therefore $F_H(p r_j)$. For $j=k$ there is just one term $F_H(r_k)$. Thus
$$
 T(q,H,r)=\sum_{j=0}^{k-1}\big(F_H(r_j)-F_H(p r_j)\big)+F_H(r_k).
$$
Since $p r_j=r_{j-1}$ modulo $2H$ for $j\ge 1$, the sum telescopes to the claimed three terms.

### Several prime factors

For odd $d$, cancel $\gcd(H,r)$ once, so that $\gcd(H,r)=1$. Write $d=q e$ with $q=p^k$ a full prime-power factor and $p\nmid e$. Partition the $d$ lifts first into the $e$ classes modulo $2He$. This gives
$$
 T(d,H,r)=\sum_{i=0}^{e-1}T(q,He,r+2Hi).
$$
If $p\mid H$, all these residues are prime to $p$, so the right side reduces to $T(e,H,r)$. Otherwise each of the three multipliers in the prime-power formula permutes the lifts modulo $2He$ onto the corresponding lifts of the multiplied residue. The right side is then a signed sum of three expressions $T(e,H,r')$. Induction on $\omega(d)$ proves the bound. Finally, $3^{\omega(d)}/d$ is a product of factors $3/p^k$ for odd prime powers. Each is at most one, and some factor is at most $3/5$ unless $d=1$ or $3$.

This sharpens the qualitative progression test in Ho2ru’s note 2625942, which already proves both outcomes occur if $2x\nmid 3m$. The example $x=33$, $m=22$, $r=-1$ from that note shows why three lifts can be exceptional. At five lifts the $4/5$ upper bound on the passing fraction is attained by $x=35$, $m=14$, $r=-2$.

## Periods and density loss at one step

Period $2L$ works for $B(A)$ by construction. Every positive multiple of $2L$ passes all the pair tests. Suppose $M$ is an eventual period and fix $x\in A$. Starting at a sufficiently large multiple of $2L$, all successive additions of $M$ must still pass the test with $x$. Write $k=2x/\gcd(2x,M)$. If $k$ is even this progression includes the residue $x$ modulo $2x$, which fails. For odd $k>1$, write $x=kH$. The progression includes $H(k-1)$ modulo $2x$ since $k-1$ is even. This yields the sign of $(k,k-1)$, which is N. Its forced move goes to $(1,k-1)$, which is P because $k-1$ is even. Thus $k=1$ for every $x$, proving $2L\mid M$.

If $E(A)$ is infinite, for any eventual period $M$ it contains the tail of at least one full class modulo $M$. Every $F_x$ with $x\in A$ must equal one on that entire class by periodicity. The class estimate forces $2x/\gcd(2x,M)$ to be $1$ or $3$. Taking the least common multiple gives $2L\mid 3M$. This particular implication already follows from Ho2ru’s qualitative test.

Let $\delta(A)$ be the density of $E(A)$. For $x\notin A$ positive, $E(A\cup\{x\})$ is contained in the intersection of $E(A)$ with the passing set of $F_x$. Averaging over the accepted classes of an eventual period $M$ gives
$$
 \delta(A\cup\{x\})\le \tfrac12(1+w(d))\,\delta(A),
 \qquad d=2x/\gcd(2x,M).
$$
For $x\in A$, $w(d)=1$ if $E(A)$ is infinite, and otherwise $\delta(A)=0$. The inequality therefore still holds. If $x>2M$ then $d>4$, proving the $4/5$ bound. For any $\eta>0$, $3^{\omega(d)}\ll_\eta d^\eta$ by absorbing the finitely many primes with $p^\eta<3$ into the constant. Hence the factor tends to $1/2$ as $x/M$ tends to infinity.

## An elementary modular obstruction for infinite sets

Let $S$ be an infinite pair-compatible set. Choose $x_1\in S$ and inductively choose $x_j\in S$ with
$$
 x_j>4\operatorname{lcm}(x_1,\ldots,x_{j-1}).
$$
This is possible because $S$ is unbounded. Put $A_j=\{x_1,\ldots,x_j\}$. The first pair test accepts exactly half the residues. On each class accepted by the previous tests, the class estimate for $m=2\operatorname{lcm}(A_{j-1})$ shows that the next test accepts at most a $4/5$ fraction. Consequently
$$
 \operatorname{dens} B(A_j)\le \tfrac12(4/5)^{j-1}.
$$
All members of $S$ outside $A_j$ lie in this periodic set. On refining the modulus to any multiple $Q$ of $2\operatorname{lcm}(A_j)$, the exceptional $j$ members occupy at most $j$ further classes. Thus
$$
 \inf_{Q\ge1}\frac{|S\bmod Q|}{Q}=0
$$
by first taking $j$ large and then $Q$ large. The same conclusion for finite sets follows immediately.

Equivalently, the upper Buck density is zero. The profinite closure of $S$ lies in each corresponding closed union of residue classes of Haar measure $|S\bmod Q|/Q$, so it is Haar-null. By [Leonetti and Tringali, *On small sets of integers*, Theorem 2.4](https://imsc.uni-graz.at/tringali/docs/leonetti-tringali_-_on_small_sets.pdf#page=4), the set has zero value for every upper quasi-density in their sense. This last interpretation is optional. The direct residue-class bound above is elementary.

## A quantitative bound for any finite list of tests

Let $Y$ be uniform modulo $2L$. For $x,z\in A$ put $g=\gcd(x,z)$, $u=x/g$, $v=z/g$. Given the class of $Y$ modulo $2g$, the two residues modulo $2x$ and $2z$ are conditionally independent. In fact the two lift indices run uniformly modulo $u$ and $v$ by the Chinese remainder theorem. The class estimate gives
$$
 |\mathbb E[F_x(Y)F_z(Y)]|\le w(u)w(v).
$$
This includes $x=z$ with $u=v=1$. On $B(A)$ all $n$ signs are positive, so
$$
 n^2\operatorname{dens}B(A)\le
 \mathbb E\left|\sum_{x\in A}F_x(Y)\right|^2
 \le \sum_{x,z\in A}w(x/g)w(z/g).
$$

**Elementary estimate, no compatibility required.** For each fixed reduced ratio $u/v$ at most $n$ ordered pairs realize it. For $uv\le n^2$ the sum is at most
$$
 n\left(\sum_{u\le n^2}\frac{3^{\omega(u)}}{u}\right)^2
 \le n(1+2\log n)^6.
$$
Indeed $3^{\omega(u)}$ counts assignments of the prime-power factors of $u$ to three boxes, at most the number of ordered triples with product $u$. Summing $1/(abc)$ over $abc\le n^2$ gives the displayed bound. For $uv>n^2$, $w(u)w(v)\ll (uv)^{-1/2}<1/n$ up to an absolute constant. This contributes $O(n)$ in total. Division by $n^2$ proves the logarithmic estimate.

**Removing the logarithms for pair-compatible sets.** The only analytic input needed is the existence of absolute $K>0$, $\delta>0$ such that each pair-compatible subset of $[1,X]$ has size at most $KX^{1-\delta}$. The [translated-interval proof](intervals.md) below supplies such a bound using the classical Weil estimate. The [earlier sparsity argument](https://github.com/gitfalconhub/open-math-results/blob/acea04128092d76451767ef47adebc1558212f04/Bacher-game/next/sparsity.md) gives $\delta=1/24$ on choosing $\varepsilon=1/24$ in its $11/12+\varepsilon$ estimate. That argument uses [Alexandru Pascadi, *Sums of Kloosterman fractions and applications*, Theorem 1.1](https://arxiv.org/pdf/2611.34917#page=2) at frequencies $1,2$. The analytic input and its application are written mathematics.

Fix $x\in A$ and group $z\in A$ by the reduced fraction $x/z=u/v$. For a fixed $u$, the resulting $v$ form a pair-compatible set because $z=(x/u)v$. For a fixed $v$, the resulting $u$ also form a pair-compatible set. Indeed for two of them, $u_1u_2(z_1,z_2)=xv(u_2,u_1)$, so scaling and swapping give the claim. In a dyadic box
$$
 U\le u<2U,\qquad V\le v<2V,\qquad U,V\in\{1,2,4,8,\ldots\},
$$
the number of entries is therefore at most a constant times
$$
 \min(UV^{1-\delta},VU^{1-\delta})
 = UV\max(U,V)^{-\delta}.
$$
Each weight is $O((UV)^{-1+\delta/4})$. Thus the contribution of this box to the row sum at $x$ is $O(\max(U,V)^{-\delta/2})$. For $\max(U,V)=2^j$ there are $2j+1$ boxes. Summing shows that **every absolute row sum of the correlation matrix is bounded by one constant**. The total is at most $Cn$, proving the $C/n$ bound.

The same argument provides a weighted form for any complex coefficients $c_x$. Symmetry of the matrix and $2|c_x c_z|\le |c_x|^2+|c_z|^2$ give
$$
 \mathbb E\left|\sum_{x\in A}c_x F_x(Y)\right|^2
 \le C\sum_{x\in A}|c_x|^2.
$$
For example the fraction of additions passing at least $(1/2+\alpha)n$ pair tests is at most $C/(4\alpha^2 n)$ for $0<\alpha\le1/2$. These are upper bounds on long-run fractions. They do not say which specific additions succeed.

## Exponential bounds when the anchors have distinct factors

Suppose $A$ contains $r\ge 1$ anchors $x_1,\ldots,x_r$ such that each fails to divide the least common multiple of the others in this list. The empty least common multiple is taken as one. Put
$$
 q_i=\frac{x_i}{\gcd(x_i,\operatorname{lcm}_{j\ne i}x_j)},\qquad
 h_i=x_i/q_i,\qquad M=\operatorname{lcm}(h_1,\ldots,h_r).
$$
Each $q_i>1$ records prime powers at which $x_i$ exceeds every other exponent. The $q_i$ are pairwise coprime, $\gcd(q_i,M/h_i)=1$, and $\operatorname{lcm}_i x_i=M\prod_i q_i$, as can be checked prime by prime. Conditional on a class $Y=y_0+2Mt$, each sign $F_{x_i}(Y)$ reads $t$ modulo $q_i$. As $t$ runs modulo $q_i$ the sign sees the full class $y_0\bmod 2h_i$. By the Chinese remainder theorem the signs are conditionally independent. Consequently
$$
 \operatorname{dens} B(A)\le 2^{-r}\prod_{i=1}^r(1+w(q_i))
 \ll 2^{-r}(\log(2r))^3.
$$
Indeed $w(q_i)\le 3/p_i$ for the least prime divisor $p_i$ of $q_i$, and the $p_i$ are distinct. The primes larger than $r^2$ contribute at most $1/r$ to $\sum_i 1/p_i$. The rest contribute at most $\log\log(r^2)+O(1)$ for $r\ge 2$. To see this, put $R=r^2$ and $s=1+1/\log R$. Then $\sum_{p\le R}\log p/p\le 2\log(R!)/R\le 2\log R$ since $\lfloor R/p\rfloor\ge R/(2p)$. Thus $\sum_{p\le R}(1/p-p^{-s})\le 2$ by $1-e^{-t}\le t$ for $t\ge0$. Euler’s product and integral comparison give $\sum_{p\le R} p^{-s}\le\log\zeta(s)\le\log(1+\log R)$. Alternatively, summing over ordinary integers gives an elementary bound $O(2^{-r}(r+1)^3)$.

Two cases give exact densities.

* If the elements of $A$ have distinct exponents of two, then $\operatorname{dens} B(A)=2^{-n}$. Order them by increasing exponent. Each new test sees an even number of lifts on every class modulo twice the previous least common multiple, so it halves the accepted fraction. The first test accepts exactly half.
* If the elements of $A$ are odd and pairwise coprime, then
  $$
  \operatorname{dens}B(A)=2^{-n-1}\left(\prod_{x\in A}(1+1/x)+\prod_{x\in A}(1-1/x)\right).
  $$
  Indeed $T(d,1,r)=F_1(r)=(-1)^r$ for odd $d$, by the prime-power identity iterated modulo two. Given the parity of $Y$, the signs are independent with means $(-1)^Y/x$, giving the formula.

## Typical residue systems

The pair bound has a probabilistic interpretation. Fix a sequence $x_1,x_2,\ldots$ of distinct positive integers. Draw a single Haar-uniform profinite integer $Y$. This means every residue modulo $m$ is uniform, with the residues for different moduli compatible under reduction. Each sign $F_{x_i}(Y)$ reads only the residue modulo $2x_i$.

If the sequence is pair-compatible, then almost surely the number of passed tests among the first $n$ is
$$
 \tfrac12 n+O_{Y,\varepsilon}\!\left(\sqrt n\,(\log(2n))^{3/2+\varepsilon}\right).
$$
For an arbitrary distinct sequence the same assertion holds with $9/2+\varepsilon$ instead of $3/2+\varepsilon$. These statements concern the fixed sequence and random residue system. They do not assert such a law for a fixed positive integer against varying anchors.

Here is the [Rademacher–Menshov dyadic method](https://terrytao.wordpress.com/2020/05/14/247b-notes-4-almost-everywhere-convergence-of-fourier-series/) applied to the second moments above. Every prefix of $[1,2^k]$ is the disjoint union of at most $k+1$ aligned dyadic intervals. By Cauchy–Schwarz, the maximum squared partial sum of the signs over these prefixes is bounded by $k+1$ times the sum of squared block sums over **all** aligned dyadic intervals. At each of the $k+1$ scales the blocks partition $[1,2^k]$, so that the sum of their second moments is $O(2^k)$ in the compatible case and $O(2^k(k+1)^6)$ in the unrestricted case. The expected maximum squared partial sum is thus $O(2^k(k+1)^2)$ or $O(2^k(k+1)^8)$ respectively. At the displayed thresholds with $n=2^k$, Markov’s inequality bounds each exceptional probability by $O_\varepsilon((k+1)^{-1-2\varepsilon})$. This is summable. Borel–Cantelli and the dyadic bounds for $2^{k-1}<n\le2^k$ give the conclusions.

See [the translated-interval argument](intervals.md) for deterministic bounds on finite intervals and the corresponding restriction on growth exponents.

## Scope, sources and replay

* [Bacher’s original question](https://mathoverflow.net/questions/401753) asks about an infinite set. The conclusions above are necessary conditions on such a set.
* [Toolbloxindex’s report](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and [Yuanhongde Wang’s answer](https://mathoverflow.net/a/518491) supply the fixed-seed eventual periodicity used for $E(A)$. Pair-only arguments do not require it.
* On the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), LDJAI (notes 932505, 934175) gave the three-term progression obstruction and zero density via Roth. Ho2ru (2625942) gave the inverse-half progression argument and the exceptional three-lift example. yuka30240 (2764521, 2764545) excluded positive ordinary integer limit points and exhibited the distinction between positive and negative integer limits. No priority or solution claim is made here.
* Run `python3 -B check.py` in this directory with Python 3.9 or later. The checker computes two-pile outcomes by direct unit subtractions until equal deletion, and compares them with the proposed identities. It tests 13,770 residue-class sums for $1\le H\le17$, $1\le d\le45$, all 2,025 ordered correlations for $1\le x,z\le45$, and all 1,092 sets of one to four anchors in $[1,13]$ for the least pair period. A proper factor of a period $P$ divides $P/p$ for some prime $p\mid P$, so the latter tests suffice. These finite checks do not prove the infinite statements or the analytic estimate.
