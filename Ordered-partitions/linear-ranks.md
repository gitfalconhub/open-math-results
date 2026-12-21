# A fixed linear range where normalized matching fails

Use the rank and boundary definitions in [the low-rank note](ordered-partitions.md). Define $\alpha(t)=(1-e^{-t})/t$, a strictly decreasing function of $t>0$.

**Theorem.** For every sufficiently large $n$ and every $k$ with
$$
 \alpha(9.1)\le k/n\le\alpha(9),
$$
the boundary at $s=11$ has strictly greater probability for a uniform ordered partition with $k$ blocks than for one with $k+1$ blocks. This disproves normalized matching for every such adjacent pair. It addresses Rossi’s normalized matching question in a linear range strictly below the range around the maximum rank. [Rossi, §6](https://arxiv.org/html/2611.34537#S6)

## A coefficient estimate with a differentiable first correction

Put $b(z)=e^z-1$ and $D=z\,d/dz$. For $1\le s<k<n$ let $P_{n,k}(s)$ be the probability that a proper initial sequence of blocks has total size $s$. Counting surjections gives exactly
$$
 P_{n,k}(s)=\frac{[z^n]b(z)^k F_s(z)}{[z^n]b(z)^k},\qquad
 F_s(z)=z^s\sum_{j=1}^s\frac{[w^s]b(w)^j}{b(z)^j}.
$$
Indeed fixing the number $j$ of blocks before the cut prescribes $s$ elements in those blocks and $n-s$ elements in the rest. Cancelling $n!$ in both counts gives this formula. All summands are positive on the real axis. Choose the unique positive $t$ solving $D\log b(t)=n/k$, equivalently $k/n=\alpha(t)$. The variance $v=D^2\log b(t)>0$ is that of a positive-truncated Poisson variable with mass proportional to $t^j/j!$, $j\ge1$. Set $w=D^3\log b(t)$.

For fixed $s$, uniformly for $t$ in a compact subinterval of $(0,\infty)$,
$$
 P_{n,k}(s)=F_s(t)+\frac{A_s(t)}{k}+O(k^{-3/2}),\qquad
 A_s(t)=-\frac{D^2F_s(t)}{2v}+\frac{w\,DF_s(t)}{2v^2}.       \tag{1}
$$
Here all derivatives and $A_s$ are smooth. To verify (1) use the Cauchy circle $z=t e^{i\theta}$ and cancel the common radial prefactors. The positive coefficients of $b$ include the consecutive powers 1 and 2, so $|b(te^{i\theta})|/b(t)<1$ uniformly on compact parameter sets and on angles bounded away from zero. For the numerator this bound applies with exponent $k-j$ in each of its finitely many summands, allowing zeros of $b$ on the circle. Near zero,
$$
 \log [b(te^{i\theta})/b(t)]-i(n/k)\theta
 =-v\theta^2/2-iw\theta^3/6+O(\theta^4)
$$
with uniformly bounded Taylor coefficients and derivatives. Thus the complementary arc $|\theta|>k^{-1/2}\log k$ makes a contribution smaller than every fixed negative power of $k$. Subtract $F_s(t)$ times the denominator integral from the numerator integral, then put $x=\sqrt k\theta$. Expand $F_s(te^{i\theta})-F_s(t)=i\theta DF_s(t)-\theta^2D^2 F_s(t)/2+O(|\theta|^3)$. The leading odd integral vanishes. The terms of relative order $k^{-1}$ come from $-x^2D^2F_s/2$ and $wx^4 DF_s/6$, integrated against $e^{-vx^2/2}$. The discarded terms in this difference integral are $O(k^{-3/2})$ relative to the Gaussian integral: the exponential remainder after its cubic term is bounded by $O(k^{-1}(x^4+x^6))$ times a fixed Gaussian on the central arc. The denominator divided by its leading term is $1+O(k^{-1})$, again by oddness. Gaussian moments give (1).

Write $t'$ for the corresponding parameter at rank $k+1$. On the compact interval in the theorem, $t-t'\asymp1/n$. The entire difference from the $A_s/k$ terms is $O(n^{-2})$, so the sign of $P_{n,k}(s)-P_{n,k+1}(s)$ is positive whenever $F'_s$ is uniformly positive there. Positivity on a slightly larger compact neighborhood follows by continuity and covers pairs crossing one endpoint.

## An explicit positive derivative

Summing the finite coefficient expression for $F_s(t)$ as a geometric series in $b(z)/b(t)$ gives, for $s\ge1$,
$$
 F_s(t)=(1-e^{-t})\frac{t^s}{s!}\sum_{r\ge1} r^s e^{-rt}.
$$
This is also the boundary probability in the renewal sequence of positive-truncated Poisson block sizes. After division by the positive quantity $(1-e^{-t})t^s e^{-t}/s!$, its derivative is
$$
 \sum_{r\ge1}r^s e^{-(r-1)t}
       \left(\frac{s}{t}+\frac1{e^t-1}-r\right).
$$
Take $s=11$ and $9\le t\le 9.1$. The first summand is at least $19/91$. Since $e^9>8000$ (sum its series through degree 16), the negative contribution of the second summand is bounded in absolute value by $(72/91)2^{11}/8000$. For $r\ge3$ bound its potential loss by $(r-110/91)r^{11}/8000^{r-1}$. Consecutive ratios are less than $(4/3)^{11}\cdot 2/8000<1/100$. The sum of the first lower bound and these negative bounds is at least
$$
 \frac{19}{91}-\frac{72}{91}\frac{2^{11}}{8000}
 -\frac{100}{99}\left(3-\frac{110}{91}\right)\frac{3^{11}}{8000^2}
 =\frac{112913}{91520000}>0 .
$$
This proves the claimed sign with an absolute margin and completes the proof.
