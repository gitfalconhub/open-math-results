# An untwisted short-interval estimate for complex powers of the divisor function

Let $f_t(m)=\tau(m)^{1+it}$, $L=\log\log X$, and put
$$
  A_h f(x)=h^{-1}\sum_{x-h<m\le x}f(m),\qquad
  M_X f=(2/X)\sum_{X/2<m\le X}f(m).
$$
For fixed $0<\eta<C-1$, uniformly in all real $t$ and
$(\log X)^{1+\eta}\le h\le(\log X)^C$, we have
$$
  \|A_h f_t-M_X f_t\|_{L^2([X/2,X],\,2dx/X)}
       \ll_{\eta,C}\log X\,\frac{\log L}{L}.                     \tag{1}
$$
Only the argument of $f_t(p)$ at primes enters the calculation below.

## Sources and their hypotheses

Use Mangerel, *Divisor-bounded multiplicative functions in short intervals*,
definition (6), equations (8)–(9), and Corollary 1.8.
Here $A=B=2,C_0=1$ since $|f_t|=\tau$ everywhere and
$|f_t(p)|=2$ for every prime. Both its Euler products, $H(f_t;X)$
and $\mathcal P_{f_t}(X)$, are $\prod_{p\le X}(1+1/p)\asymp\log X$.
Fix any $0<\sigma<\tfrac23(1-2/\pi)$.
The corollary gives (1) with the centroid $M_X f_t$ replaced by
$$
     C_t(x)=\left(h^{-1}\int_{x-h}^x u^{i\beta}du\right)
                        M_X(f_t(m)m^{-i\beta}),                  \tag{2}
$$
where $\beta\in[-X,X]$ minimizes
$$
    D_t(v;X)=2\sum_{p\le X}\frac{1-\cos(\theta-v\log p)}p,
    \qquad \theta=t\log2\bmod 2\pi\in[-\pi,\pi].
$$
Indeed $\log(h/H(f_t;X))\asymp_{\eta,C} L$, so the square root of
the first error in that corollary is $O_{\eta,C}(\log L/L)$.
The second error is smaller. [Mangerel, equations (6)–(11) and Corollary 1.8](https://arxiv.org/html/2108.11401#S1.SS4)

Choose a fixed $\theta_0>0$ sufficiently small that
$2(1-\cos\theta_0)<\sigma/4$.

### Prime arguments close to zero

If $|\theta|\le\theta_0$, then $D_t(0;X)\le\sigma L/4+O(1)$.
Mangerel's (8), used at $v=0$, therefore gives
$$
    \log(1+|\beta|\log X)\le L/3
$$
for all sufficiently large $X$. Hence $|\beta|\le(\log X)^{-2/3}$.
For $X/2\le m\le X$ and $x-h\le u\le x$, $x\in[X/2,X]$,
we have $|(u/m)^{i\beta}-1|\ll |\beta|$. It follows that
$$
    \sup_x |C_t(x)-M_X f_t| \ll (\log X)^{-2/3}M_X\tau
      \ll (\log X)^{1/3}.
$$

### Prime arguments away from zero

If $|\theta|>\theta_0$, there is an absolute $c>0$ such that
$$
               D_t(v;X)\ge cL,\qquad |v|\le 2X.                \tag{3}
$$
For $|v|\le(\log X)^{-1/2}$ restrict to $p\le\exp((\log X)^{1/4})$.
Their reciprocal mass is $L/4+O(1)$ and $|v|\log p=o(1)$, so
$|1-e^{i(\theta-v\log p)}|\gg_{\theta_0}1$ throughout.

For $(\log X)^{-1/2}<|v|\le2X$, fix a large absolute integer $Q$.
There is $1\le q\le Q$ with $|1-e^{iq\theta}|\le 2\pi/Q$.
The nonnegative $\tau$ has minimizing frequency zero, so (8) applied
to $\tau$ at scale $2QX$ and frequency $qv$ gives
$$
     \sum_{p\le X}\frac{|1-p^{-iqv}|^2}p\ge(\sigma/2)L-O_Q(1).
$$
Here $\log(1+|qv|\log(2QX))\ge L/2$, and removing $X<p\le2QX$
costs $O_Q(1)$. On the other hand, the weighted triangle inequality
and $|1-z^q|\le q|1-z|$ for $|z|=1$ show that the square root of the
left side is at most
$$
 \frac{2\pi}{Q}\Big(\sum_{p\le X}1/p\Big)^{1/2}
             +q\,D_t(v;X)^{1/2}.
$$
Choose $Q$ with $2\pi/Q<\tfrac12\sqrt{\sigma/3}$. This proves (3).

Apply Tenenbaum's **corrected** Corollary 2.1 to each of
$g=f_t$ and $g(m)=f_t(m)m^{-i\beta}$, with real majorant $r=\tau$
and $T=L^8$, at $Y=X,X/2$. Its prime-power hypothesis holds
uniformly since
$\sum_p\sum_{a\ge2}(a+1)(a\log p)^2/p^a<\infty$.
Its uniform lower bound for $\sum_{y<p\le Y}r(p)/p$ follows from
Mertens' theorem. Every candidate frequency defining $m_g(Y;T)$
lies within $[-2X,2X]$ after the original twist is restored. Replacing
$X$ by $X/2$ in (3) changes $D_t$ by $O(1)$. Consequently
$m_g(Y;T)\gg L$. The corollary bounds the ratio of the absolute
summatory mean of $g$ to the summatory mean of $\tau$ by
$(1+m_g)e^{-m_g}+T^{-1/2}+1/\log Y\ll L^{-4}$.
Taking the difference of the two summatory estimates yields
$$
      |M_X f_t|+|M_X(f_t(m)m^{-i\beta})|\ll (\log X)L^{-4}.
$$
The multiplier in (2) has modulus at most one. This completes (1).
[Tenenbaum, corrected Corollary 2.1, p. 6](https://tenenb.perso.math.cnrs.fr/PPP/Wirsing-Halasz.pdf#page=6)

## Checks for the coverage application

For an integer $h$, the short sum in (1) is constant on every interval
$[n,n+1)$. Applying it to $x=n-1$ yields exactly the integers
$n-h,\ldots,n-1$. For even integral $X$, this gives the full discrete
average for $X/2<n\le X$. For arbitrary dyadic scales the one endpoint
may instead be dropped. Smooth translates $W_j(s)=W(s-j\delta)$ have
identical Fourier $L^1$ norm, so Minkowski and (1) give the same bound
times a constant depending only on $W,\delta$ for every
$\tau(m)W_j(\log\tau(m))$, uniformly in $j$.

The mass of the complement of
$|\log\tau(m)-2\log2\,L|\le A\sqrt L$ in $M_X\tau$ is
$O(e^{-A}\log X)$, uniformly for fixed $A\ge1$.
To see this, Shiu's theorem (Mangerel, Lemma 3.2) on the dyadic interval
gives, uniformly for $|v|\le1$,
$$
 M_X(\tau^{1+v})\ll (\log X)^{2^{1+v}-1}.
$$
All these functions are bounded by $d_2^2$, as required by that lemma.
Apply the bound with $v=\pm L^{-1/2}$. The exponent of the resulting
ratio to $\log X$ is at most
$(2^{1+v}-2)L-v(2\log2)L-A=-A+O(1)$.
[Mangerel, Lemma 3.2](https://arxiv.org/html/2108.11401#S3)

If $h_j=\lfloor e^{j\delta-\delta}\rfloor-3$,
$D_j=e^{j\delta+\delta}$, and $W_j\ge0$ is supported on
$[j\delta-\delta,j\delta+\delta]$, each positive summand
$\tau(m)W_j(\log\tau(m))/D_j$ with $n-h_j\le m<n$ witnesses
$\tau(m)>n-m+2$. On summing over $j$, each $m$ is charged by at
most one, since $\tau(m)/D_j\le1$ on the support and the $W_j$ sum
to one. The central $O_{A,\delta}(\sqrt L)$ bins give an accumulated
mean approximation error $O_{A,\delta}(\log X\log L/\sqrt L)$.
Their factors $h_j/D_j=e^{-2\delta}+o(1)$ uniformly, as
$j\delta=2\log2\,L+O_A(\sqrt L)$.
Include every support touching $|s-2\log2\,L|\le A\sqrt L$.
The deterministic comparison then captures at least
$(e^{-2\delta}-o(1))(1-O(e^{-A}))\log X$, by the preceding tail estimate
and $M_X\tau=\log X+O(1)$. Taking $A\to\infty$, $\delta\to0$
after $X\to\infty$ proves the claimed lower normal bound. The exact
dyadic mean of the total violation count gives the complementary upper
in mean absolute deviation. This argument establishes no priority claim.
