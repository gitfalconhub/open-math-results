# Higher moments for simultaneous pair tests

This is a written proof for [Roland Bacher’s game](https://mathoverflow.net/questions/401753). It uses the [elementary residue-class estimate](README.md) and, for the finite-interval result only, [Fourier completion](intervals.md). The higher-moment argument has no Lean verification.

For a nonempty finite set $A$ of positive integers let $B(A)$ be the positive integers passing every two-pile test against $A$. Write $F_m(y)=+1$ if the player to move loses on $(m,y)$ and $-1$ otherwise, with its periodic extension to all integers. Take $Y$ uniform modulo $2\operatorname{lcm}(A)$. Write $n=|A|$.

## Conclusions

For every fixed positive integer $k$ and every $\varepsilon>0$, if $A\subseteq[1,X]$ then

$$
 \operatorname{dens} B(A)\ll_{k,\varepsilon}\frac{X^\varepsilon}{n^k}.
$$

No compatibility between the anchors is required. The same upper bound holds for the density of valid single additions to the full game, since each must pass the pair tests. If $X\le n^C$ for some fixed $C>0$, the bound is $O_{C,H}(n^{-H})$ for every fixed $H>0$. For example take an integer $k>H$ and $\varepsilon=(k-H)/C$.

The dependence on the sizes of the anchors matters. Below we construct arbitrarily large sets $A$ with $\operatorname{dens} B(A)\ge 1/(8n)$ when $A$ is unrestricted. This example concerns pair tests against the anchors, with no assertion about the full game.

## A weighted form

Write $\tau_j(m)$ for the number of ordered factorizations of $m$ into $j$ positive integers, allowing ones. Put

$$
 w(q)=
 \begin{cases}
 0 & q\text{ even},\\
 3^{\omega(q)}/q & q\text{ odd},
 \end{cases}
 \qquad C_0=\left(\sum_{q\ge1}w(q)^2\right)^{1/2},
 \qquad J=2^{2k-1}.
$$

Here $\omega(q)$ counts the distinct prime factors. The constant $C_0$ is finite because $3^{\omega(q)}\ll q^{1/4}$ by separating the finitely many primes below $3^4$. For any complex numbers $c_m$,

$$
 \mathbb E\left|\sum_{m\in A} c_m F_m(Y)\right|^{2k}
 \le C_0^{2k}\left(\sum_{m\in A}|c_m|^2\,\tau_J(m)\right)^k.
 \tag{1}
$$

Taking $c_m=1/\tau_J(m)$ and restricting the left side to $B(A)$ yields

$$
 \operatorname{dens} B(A)
 \le \frac{C_0^{2k}}{\left(\sum_{m\in A}1/\tau_J(m)\right)^k}.
 \tag{2}
$$

In particular the bound is $O_{k,R}(n^{-k})$ if each anchor has at most $R$ prime factors counted with multiplicity, since $\tau_J(m)\le J^R$ by assigning the factors to boxes. In general $\tau_J(m)\ll_{J,\eta}m^\eta$ for every $\eta>0$. Indeed at $p^a$ the factor $\binom{a+J-1}{J-1}$ is at most $J^a$, hence at most $p^{a\eta}$ for all sufficiently large primes. For each smaller prime the factor is polynomial in $a$ and can be bounded by a constant times $p^{a\eta}$. Taking $\eta=\varepsilon/k$ in (2) proves the first assertion.

## Proof of (1)

Expand the moment and take absolute values term by term. In a tuple $m_1,\ldots,m_{2k}\in A$, repetitions allowed, put

$$
 q_i=\frac{m_i}{\gcd(m_i,\operatorname{lcm}_{j\ne i}m_j)},\quad
 a_i=m_i/q_i,\quad B=\operatorname{lcm}_i a_i.
$$

For each prime, only an index with a unique highest exponent can contribute that prime to $q_i$. The exponent in $B$ is the second largest, counting multiplicity. Thus the $q_i$ are pairwise coprime, $\gcd(B/a_i,q_i)=1$ and $\operatorname{lcm}_i m_i=B\prod_i q_i$. Conditional on $Y$ modulo $2B$, write $Y=y_0+2Bt$. The factors $F_{m_i}(Y)$ use independent residues $t\bmod q_i$ by the Chinese remainder theorem. Each samples every lift of $y_0\bmod 2a_i$ once modulo $2m_i$. The class estimate therefore gives

$$
 \left|\mathbb E\prod_i F_{m_i}(Y)\right|\le\prod_i w(q_i).
$$

Fix the $q_i$. For each prime $p$ and positive level $\ell$ with $p^\ell$ dividing some $m_i$, consider the set $U=\{i:p^\ell\mid m_i\}$. A level belonging to just one index is already counted in $q_i$. For every $U$ with $|U|\ge2$, let $t_U$ be the product of one copy of $p$ for each level with index set $U$, using one for an empty product. Then

$$
 m_i=q_i\prod_{U\ni i,\ |U|\ge2}t_U.
$$

The tuple of $t_U$ determines the original tuple when the $q_i$ are fixed. For an upper bound we may sum over all independent positive integer values of the $t_U$ up to $X=\max A$, dropping the restrictions on which prime levels can occur together. Extend $c_m$ by zero outside $A$ and let

$$
 g_i\big((t_U)_{U\ni i}\big)=
 \left|c_{q_i\prod_{U\ni i}t_U}\right|.
$$

Each variable $t_U$ occurs in exactly $|U|\ge2$ of these functions. Consequently,

$$
 \sum_{(t_U)}\prod_i g_i\ \le\
 \prod_i\left(\sum_{(t_U)_{U\ni i}}g_i^2\right)^{1/2}.
$$

To see this, sum one variable at a time with all the others fixed. For a variable appearing in $s$ factors, Hölder gives the product of their $\ell^s$ norms in this variable. Each is at most the corresponding $\ell^2$ norm since $s\ge2$ and we use counting measure. Keep the factors free of this variable unchanged and repeat. Successive $\ell^2$ norms give the joint $\ell^2$ norm.

There are exactly $J-1$ sets $U$ of size at least two containing any given index. The squared norm for index $i$ is therefore

$$
 D(q_i)=\sum_{\substack{m\in A\\q_i\mid m}}|c_m|^2\tau_{J-1}(m/q_i).
$$

Finally enlarge the sum to all $q_i\ge1$ independently. The upper bound becomes

$$
 \left(\sum_{q\ge1} w(q)\sqrt{D(q)}\right)^{2k}
 \le C_0^{2k}\left(\sum_{q\ge1}D(q)\right)^k.
$$

The identity $\sum_{q\mid m}\tau_{J-1}(m/q)=\tau_J(m)$ proves (1).

## A finite interval version

For an interval $I$ of $Y_0$ consecutive integers, Lemma 2 in [the interval argument](intervals.md) applies to each of the $n^{2k}$ terms of the unweighted moment. Each term has an incomplete-sum error $O_{k,\varepsilon}(X^{k+\varepsilon})$. The complete moment is $O_{k,\varepsilon}(n^k X^\varepsilon)$ by (1). Since the sum of the signs equals $n$ at every passing integer, division by $n^{2k}$ gives

$$
 |B(A)\cap I|\ll_{k,\varepsilon}
 X^\varepsilon\big(Y_0/n^k+X^k\big).
$$

This is useful for intervals long compared with the scale of the anchors. The error can dominate on short intervals.

## Why a bound purely in terms of the number of anchors is harder

Let $Q\ge3$ be odd. For any nonempty set $D$ of odd integers in $[1,Q]$, put

$$
 L=\operatorname{lcm}(1,3,\ldots,Q),\qquad N=L^3,\qquad
 A=\{N/d:d\in D\}.
$$

Then

$$
 \operatorname{dens} B(A)\ge\frac{1}{4Q}.
 \tag{3}
$$

To prove it, first take $y$ uniformly among odd residues modulo $2N$. Put $t=\gcd(y,N)$. The probability that $t$ does not divide $L$ is at most

$$
 \sum_{p\mid L}p^{-v_p(L)-1}\le\sum_{j=3}^{\infty}j^{-2}\le\frac12,
$$

where $v_p(L)$ is the exponent of $p$ in $L$. This uses the union bound and uniformity modulo divisors of the odd integer $N$. For each fixed $t\mid L$, condition on this gcd. Then $N'=N/t$ is a multiple of $L^2$ and $y/t$ is uniform over units modulo $2N'$. Its inverse is uniform too. Let $M=N'/Q$. This odd number is a multiple of $L$ and has exactly the same prime divisors as $N'$.

There are precisely $\varphi(M)/2$ integers $j$ with $1\le j<M$ and $\gcd(j,2N')=1$, since $j\mapsto M-j$ pairs the even and odd units modulo $M$. Also $\varphi(2N')=Q\varphi(M)$. Thus with conditional probability $1/(2Q)$ the inverse of $y/t$ is $-j$ modulo $2N'$ for such a $j$. This implies every pair test passes. Indeed the scaled anchor $N'/d$ is odd, divides $N'$, and satisfies $N'/d\ge M>j$, so the inverse modulo $2N'/d$ lies in its second half. The [inverse-half criterion](README.md) gives the desired sign. In the same way the inverse $+j$ occurs with the same probability and makes every test fail.

Translation by $N$ maps odd residues to even ones and reverses all signs, since $N$ is an odd multiple of every anchor. Therefore at least $1/(4Q)$ of the odd residues and at least $1/(4Q)$ of the even residues pass every test. This proves (3).

Taking all odd $d\le Q$ gives $n=(Q+1)/2$, so (3) implies the lower bound $1/(8n)$. In particular no uniform $O(n^{-1-\delta})$ estimate with fixed $\delta>0$ can hold for arbitrary anchors.

When $D$ is pair-compatible, so is $A$. Scaling the pair $(N/d_1,N/d_2)$ by $d_1d_2$ gives $(Nd_2,Nd_1)$. It follows that a bound $C_k/n^k$ for all pair-compatible sets with no scale dependence would imply $|D|\le(4C_kQ)^{1/k}$ for every odd pair-compatible $D\subseteq[1,Q]$. Splitting by the exact power of two and summing a geometric series would then give $O_k(X^{1/k})$ for all pair-compatible sets in $[1,X]$. The reciprocal construction thus connects the proposed improvement to a much stronger sparsity problem. It does not disprove that improvement in the compatible case.
