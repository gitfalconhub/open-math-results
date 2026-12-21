# A bound on every translated interval and a growth constraint

This is a written proof for [Bacher’s game](https://mathoverflow.net/questions/401753). It uses the elementary two-pile lemmas from [the pair-density note](README.md), and the classical Weil bound for Kloosterman sums. No Lean verification is claimed here.

Let $S$ be any set of positive integers whose distinct pairs are all P, meaning losses for the player to move. Write $A(t)=|S\cap[1,t]|$. We obtain two different constraints.

1. For every interval $I$ of $X$ consecutive integers and every $\varepsilon>0$,
   $$
   |S\cap I|\ll_\varepsilon X^{11/12+\varepsilon}
   $$
   with the constant independent of the location of $I$. The [earlier argument](https://github.com/gitfalconhub/open-math-results/blob/acea04128092d76451767ef47adebc1558212f04/Bacher-game/next/sparsity.md) obtains the same exponent for $[1,X]$ via Pascadi’s bilinear estimate. Below the moduli are the short differences between elements, which removes the dependence on the initial point.
2. Suppose $S$ is infinite, with lower and upper growth exponents
   $$
   \lambda=\liminf_{t\to\infty}\frac{\log A(t)}{\log t},
   \qquad \Lambda=\limsup_{t\to\infty}\frac{\log A(t)}{\log t}.
   $$
   Then $\Lambda(1+\lambda)\le 1$, and in particular $\lambda\le(\sqrt5-1)/2$. This improves the exponent along infinitely many cutoffs, and for the full sequence of cutoffs when the two exponents agree. It gives no universal $O(X^{(\sqrt5-1)/2})$ bound. Sparse infinite sequences remain possible under these restrictions.

## Fourier bounds from the two-pile game

Use the $2x$-periodic pair signs $F_x(y)$ from [the elementary argument](README.md), equal to $+1$ on P and $-1$ on N. Write $e(t)=\exp(2\pi i t)$ and use normalized transforms
$$
 \widehat F_x(h)=\frac1{2x}\sum_{y\bmod 2x}F_x(y)e(-hy/(2x)).
$$

**Lemma 1.** Uniformly in the frequency $h$, $|\widehat F_x(h)|\ll_\varepsilon x^{-1/2+\varepsilon}$.

To prove this, separate residues by $t=\gcd(x,y)$. Set $m=x/t$ and write $y=tz$. The resulting sum before normalization ranges over $z\bmod 2m$ with $\gcd(z,m)=1$ and summand $F_m(z)e(-hz/(2m))$. If $m$ is even these are precisely the units modulo $2m$. If $m$ is odd, the even residues in the sum are obtained by translating the units by $m$, which reverses the sign of $F_m$ and multiplies the character by $(-1)^h$. Thus it suffices to bound the unit sum, with a factor of at most two.

Put $c=2m$ and let $s_c$ be $+1$ on the first half of $[1,c]$, $-1$ on the second, extended periodically. On units, the inverse-half criterion gives $F_m(z)=(-1)^m s_c(\bar z)$, with $z\bar z\equiv 1\bmod c$. We have $\widehat s_c(0)=0$ and $|\widehat s_c(k)|\ll1/\min(k,c-k)$ for $0<k<c$ by summing geometric series. Expanding $s_c$, we use the [classical Weil bound as stated in Pascadi, Lemma 2.4, equation (2.1)](https://arxiv.org/pdf/2611.34917#page=7)
$$
 \left|\sum_{z\bmod c,\ (z,c)=1} e((a z+b\bar z)/c)\right|
 \ll \tau(c)\sqrt{c\gcd(a,b,c)}
$$
for integers $a,b$ and $c\ge1$. Here $\tau$ is the divisor function. Since
$$
 \sum_{1\le k\le c/2}\frac{\sqrt{\gcd(k,c)}}k
 \le \sum_{d\mid c}d^{-1/2}\sum_{j\le c/(2d)}\frac1j
 \le \tau(c)(1+\log c),
$$
the unit sum is $O(\sqrt c\,\tau(c)^2(1+\log c))$. Summing over $m\mid x$ and dividing by $2x$ gives Lemma 1 by the elementary divisor estimate $\tau(x)\ll_\eta x^\eta$ for every $\eta>0$. This estimate follows by bounding $a+1\le 2^a\le p^{a\eta}$ at large primes and absorbing the finite suprema at the other primes.

**Lemma 2.** Fix $r\ge2$, integers $b_i$ and positive $m_i\le D$. Let
$$
 G(y)=\prod_{i=1}^r F_{m_i}(y+b_i),\qquad P=2\operatorname{lcm}(m_1,\ldots,m_r),
$$
and let $\langle G\rangle$ denote its mean modulo $P$. For every finite interval $J$ of integers,
$$
 \sum_{y\in J}G(y)=|J|\langle G\rangle+O_{r,\varepsilon}(D^{r/2+\varepsilon}).
$$
Indeed, summing the $r$ frequencies in $\mathbb R/\mathbb Z$ gives the full subgroup of fractions with denominator dividing $P$. Each frequency has exactly $\prod_i(2m_i)/P$ preimages since this is a surjective homomorphism from the product of the $r$ frequency groups. A translation only changes the phase of a Fourier coefficient. Lemma 1 with a sufficiently small epsilon bounds every normalized coefficient of $G$ by $O_{r,\varepsilon}(D^{r/2+\varepsilon/2}/P)$. The sum of the absolute values of all nonconstant geometric sums over $J$ is $O(P\log(2P))$. Using $P\le (2D)^r$ proves Lemma 2.

## A sum of complete fourth moments

For $m_1,\dots,m_4\le D$ define
$$
 q_i=\frac{m_i}{\gcd(m_i,\operatorname{lcm}_{j\ne i}m_j)},\qquad
 a_i=m_i/q_i,\qquad B=\operatorname{lcm}(a_1,\ldots,a_4).
$$
For each prime, the exponent in $B$ is the second-largest exponent among the four $m_i$, counted with repetitions. The $q_i$ are pairwise coprime. Moreover $\gcd(B/a_i,q_i)=1$, and $\operatorname{lcm}_i m_i=B\prod_i q_i$. These assertions follow by inspecting a prime at which a single exponent exceeds all the others, the only case in which a $q_i$ contains this prime.

Conditioning a uniform residue modulo $2\operatorname{lcm}_i m_i$ on its value modulo $2B$, write it as $y_0+2Bt$. Each translated factor $F_{m_i}(y_0+b_i+2Bt)$ depends on $t$ modulo $q_i$. As $t$ runs modulo $q_i$, it visits the full class $y_0+b_i\bmod 2a_i$ in modulus $2m_i$. By the Chinese remainder theorem the indices are independent. The class estimate in [the pair-density note](README.md) therefore gives
$$
 |\langle G\rangle|\le \prod_i w(q_i),\qquad
 w(q)\le 3^{\omega(q)}/q.
$$

Every prime exponent in $B$ is attained in at least two of the $a_i$. It follows that $B^2\mid\prod_i a_i$, hence $B\le D^2$. For fixed $B$ there are at most $\tau(B)^4$ choices for the four $a_i$. Summing separately over the $q_i\le D$ costs at most $(1+\log D)^{12}$, by the ordered-triple estimate in the pair-density note. Thus
$$
 \sum_{1\le m_1,m_2,m_3,m_4\le D}|\langle G\rangle|\ll_\varepsilon D^{2+\varepsilon}.
$$
Here the shifts $b_i$ may depend on the tuple of moduli, since the majorant is independent of the shifts.

## Counting pairs at short distances

Let $f$ be the indicator of $S\cap I$, extended by zero on all integers outside $I$, and put $n=\sum f$. Set $D=\lfloor X^{1/3}\rfloor$ and
$$
 Q=\sum_y\sum_{d=1}^{D} f(y)f(y+d).
$$
Breaking $I$ into $\lceil X/D\rceil$ consecutive blocks of length at most $D$ and applying Cauchy–Schwarz to their occupancies gives $2Q+n\ge n^2/\lceil X/D\rceil$. We may assume $n\ge4\lceil X/D\rceil$, since otherwise the desired bound already holds. Then $Q\gg n^2D/X$ and $Q\ge n$.

For every counted pair, $(y,y+d)$ is P. Its unique move reaches $(y,d)$, so $F_d(y)=-1$. Cauchy–Schwarz gives
$$
 Q^2=\left|\sum_y f(y)\sum_{d=1}^{D}f(y+d) F_d(y)\right|^2
 \le n\sum_{y\in\mathbb Z}\left|\sum_{d=1}^{D}f(y+d)F_d(y)\right|^2.
$$
After expanding the square, write $z=y+d$ and let the second distance be $d+u$. Then $F_d(y)=-F_d(z)$ and $F_{d+u}(y)=-F_{d+u}(z+u)$. The sum on the right, apart from the factor $n$, is
$$
 \sum_{|u|<D}\sum_{z\in I} f(z) f(z+u) K_u(z),
 \qquad K_u(z)=\sum_{\substack{1\le d\le D\\1\le d+u\le D}}
       F_d(z) F_{d+u}(z+u).
$$
The sum of the weights $f(z)f(z+u)$ in this expression is at most $n+2Q$. Applying Cauchy–Schwarz again yields
$$
 Q^4\le n^2(n+2Q)\sum_{|u|<D}\sum_{z\in I}|K_u(z)|^2.
$$

Expanding the last square gives $O(D^3)$ tuples $(u,d,e)$. Their ordered moduli $(d,d+u,e,e+u)$ uniquely identify these tuples, including the diagonal cases. The preceding fourth-moment bound controls the sum of their complete means. Lemma 2 controls each incomplete error by $O_\varepsilon(D^{2+\varepsilon})$. We obtain
$$
 \sum_{|u|<D}\sum_{z\in I}|K_u(z)|^2
 \ll_\varepsilon X D^{2+\varepsilon}+D^{5+\varepsilon}
 \ll_\varepsilon X D^{2+\varepsilon}.
$$
As $n+2Q\le 3Q$, this implies $Q^3\ll_\varepsilon n^2 X D^{2+\varepsilon}$. Inserting $Q\gg n^2D/X$ gives $n^4\ll_\varepsilon X^4D^{-1+\varepsilon}$. Choosing the epsilon sufficiently small proves the first bound uniformly in the location of $I$.

## Counting larger candidates against smaller anchors

Let $A$ be any nonempty finite pair-compatible set of $n$ anchors at most $X$. For a length-$Y$ interval $J$, write $B(A)$ for the positive integers passing all $n$ pair tests. By Lemma 2 with $r=2$,
$$
 n^2 |B(A)\cap J|
 \le \sum_{y\in J}\left|\sum_{x\in A}F_x(y)\right|^2
 =Y\mathbb E\left|\sum_{x\in A} F_x\right|^2
     +O_\varepsilon(n^2 X^{1+\varepsilon}),
$$
where the expectation is over a common period. The correlation estimate from [the pair-density note](README.md) gives
$$
 |B(A)\cap J|\ll_\varepsilon Y/n+X^{1+\varepsilon}.
$$
There is no circular dependence. Its $O(n)$ second-moment bound needs only a power saving on initial intervals, supplied by the previous section. Alternatively, its elementary estimate gives an extra factor $(1+\log n)^6$ on $Y/n$, which does not affect the growth exponents.

For an infinite pair-compatible set $S$, apply this estimate to its anchors at most $X$ and $J=[1,Y]$, with $1\le X\le Y$ and $A(X)>0$. The remaining candidates in $S$ pass the tests. Adding back the at most $X$ anchors gives
$$
 A(Y)\ll_\varepsilon Y/A(X)+X^{1+\varepsilon}.
$$
If $\lambda=0$ the desired inequality $\Lambda(1+\lambda)\le 1$ is automatic. Otherwise fix $0<\eta<\lambda$ and use $A(X)\ge X^{\lambda-\eta}$ for sufficiently large $X$. Taking $X=\lfloor Y^{1/(1+\lambda)}\rfloor$, $\varepsilon=\eta$ yields
$$
 \Lambda\le\frac{1+\eta}{1+\lambda}.
$$
Letting $\eta\to0$ proves the assertion. Finally $\lambda\le\Lambda$ gives $\lambda^2+\lambda\le1$.

## Checks

Run `python3 -B intervals.py` with [check.py](check.py) in the same directory. The finite checks exercise the complete-mean majorant for shifted factors and the two Cauchy–Schwarz steps on translated intervals, including repeated moduli and boundary terms. The analytic input and the asymptotic conclusions rely on the written proof above.
