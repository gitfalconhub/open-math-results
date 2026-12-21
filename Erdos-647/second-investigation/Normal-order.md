# The typical number of failed divisor tests

Write τ for the positive divisor function. For an integer n≥1 put
$$
B(n)=\#\{1\le m<n:m+\tau(m)>n+2\}.
$$
Thus $B(n)=0$ is exactly the Erdős–Selfridge barrier condition. The statistic studied here counts the preceding integers that witness a failure. Kenny Choi studies the largest margin of failure and also gives numerical mean overlap counts. Erdős, Pomerance and Sárközy earlier studied the analogous count with the number of distinct prime factors in place of the divisor function. [Erdős, 1979](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=2) · [Choi’s counting experiments](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L3154-L3188) · [Erdős, Pomerance and Sárközy, 1987](https://www.renyi.hu/~p_erdos/1987-15.pdf#page=6)

**Claim.** As $X\to\infty$ through even integers,
$$
\frac{2}{X}\sum_{X/2<n\le X}\left|\frac{B(n)}{\log X}-1\right|\longrightarrow0.
$$
In particular $B(n)/\log n\to1$ in natural density. This statement permits an infinite exceptional set including numbers with zero failures. The prior-work comparison is limited to the sources examined.

### Short interval input

Write $L=\log\log X$, $P=\log X$ and $f_t(m)=\tau(m)^{1+it}$. For integer $h$ in $P^{1.2}\le h\le P^{1.6}$, uniformly over all real $t$, we use
$$
\left(\frac2X\sum_{X/2<n\le X}\left|
 \frac1h\sum_{n-h\le m<n} f_t(m)
 -\frac2X\sum_{X/2<m\le X} f_t(m)\right|^2\right)^{1/2}
 \ll P\frac{\log L}{L}.
\tag{1}
$$
This is an application of Alexander Mangerel’s short-interval theorem. For completeness the companion note establishes how to remove the twisting factor appearing in his theorem, including frequencies for which $t\log2$ is close to a multiple of $2\pi$. The functions are multiplicative, have absolute value $\tau$, and have value $2e^{it\log 2}$ at every prime. Their short-interval scale $H(f;X)=\prod_{p\le X}(1+1/p)\asymp P$. Mangerel’s continuous averages transfer to integer centers because the endpoints are integers and the short sum is constant on each unit interval. In particular $x\in[n-1,n)$ gives precisely $n-h\le m<n$ in the sum $x-h<m\le x$. [Mangerel, Corollary 1.8 in the arXiv version](https://arxiv.org/html/2108.11401#S1) · [Untwisting the mean](Untwisting.md)

### Which values of the divisor function carry its mean?

Give each $m\in(X/2,X]$ weight $\tau(m)$, with total weight $(1+o(1))XP/2$ by the divisor summatory formula. Set $\mu=2(\log2)L$. For each fixed $A>1$ the weight of $|\log\tau(m)-\mu|>A\sqrt L$, divided by $XP/2$, is $O(e^{-A})$, with an absolute constant for large $X$. Indeed, for $|v|\le1/4$,
$$
\frac2X\sum_{X/2<m\le X}\tau(m)^{1+v}\ll P^{\,2^{1+v}-1}.
$$
This follows from Shiu’s mean-value bound, uniformly here since $\tau(m)^{1+v}\le\tau(m)^2$ and its prime values are $2^{1+v}$. Apply exponential Markov with $v=\pm1/\sqrt L$. The linear term in $(2^{1+v}-2)L$ is $v\mu$, and the remainder is $O(v^2L)=O(1)$. [Mangerel, Lemma 3.2, citing Shiu](https://arxiv.org/html/2108.11401#S3)

### Counting intervals of different lengths

Fix $0<\delta<1/10$. Choose a nonnegative smooth partition of unity on the real line consisting of translates $W_j(s)=W(s-j\delta)$, where $W$ is supported on $[-\delta,\delta]$. For example, normalize a bump positive on $(-\delta,\delta)$ by the sum of its translates. The integral of the absolute value of its Fourier transform is finite, with a constant allowed to depend on $\delta$. Retain indices $j$ with $|j\delta-\mu|\le A\sqrt L+\delta$. Their number is $O_{A,\delta}(\sqrt L)$, and all weight inside the central interval is retained.

Let $h_j=\lfloor e^{j\delta-\delta}\rfloor-3$ and $D_j=e^{j\delta+\delta}$. Uniformly on the retained indices $h_j=P^{2\log2+o(1)}$, so (1) applies. Whenever $W_j(\log\tau(m))>0$, we have $h_j+3\le\tau(m)\le D_j$. Therefore every $m$ in $[n-h_j,n)$ with positive weight genuinely violates at $n$. Its contribution across all indices is at most one, since $\tau(m)/D_j\le1$ on the support of each term. Thus
$$
B(n)\ge \sum_{j}\frac{1}{D_j}\sum_{n-h_j\le m<n}\tau(m)W_j(\log\tau(m)).
\tag{2}
$$

For each $j$, Fourier inversion represents the weighted summand $\tau(m)W_j(\log\tau(m))$ as an absolutely convergent integral of $f_t(m)$, multiplied by the translated Fourier transform of $W$. Its absolute integral is independent of $j$. By (1) and the triangle inequality in $L^2$, its short mean at length $h_j$ differs from its dyadic long mean $a_j$ by at most $O_\delta(P\log L/L)$ in that norm. The weights $h_j/D_j$ are at most one and equal $e^{-2\delta}+o(1)$ uniformly. The total $L^1$ error in replacing the right side of (2) by $\sum_j (h_j/D_j)a_j$ is $O_{A,\delta}(P\log L/\sqrt L)=o(P)$. The deterministic sum is at least $(e^{-2\delta}-o(1))(1-O(e^{-A})-o(1))P$ by the weighted tail bound and the divisor summatory formula. Consequently the mean of $(1-B(n)/P)_+$ on the dyadic interval tends to zero by first taking $X\to\infty$, then $A\to\infty$ and $\delta\to0$.

### Matching the upper side

Double counting gives
$$
\sum_{n\le x} B(n)=\sum_{m\le x}\min\bigl(x-m,(\tau(m)-3)_+\bigr).
$$
Replacing the minimum by $(\tau(m)-3)_+$ incurs $O(\sqrt x)$ for integer $x$, since $\tau(m)\ll m^{1/4}$ and only the last $O(x^{1/4})$ summands can change. Also $(\tau(m)-3)_+=\tau(m)-3+2\mathbf1_{m=1}+\mathbf1_{m\ \mathrm{prime}}$. The classical hyperbola summation formula now gives mean $\log x+2\gamma-4+\pi(x)/x+O(x^{-1/2})$. Taking two endpoints yields a dyadic mean $P+O(1)$. Since $|z-1|=(z-1)+2(1-z)_+$, the claimed $L^1$ convergence follows. Markov’s inequality and dyadic summation give the natural-density assertion, as $\log n=P+O(1)$ on the dyadic interval.

### An explicit rate

One may take $W_j(s)=w(s/\delta-j)$ for a fixed smooth unit-scale partition. Its Fourier $L^1$ norm stays constant under dilation and translation. The relative mean deficit from the preceding argument is bounded by a constant times
$$
\delta+e^{-A}+\frac{(1+A)\log L}{\delta\sqrt L}+o(P^{-1/10})
$$
when $A=\log L$, since all lengths then remain between $P^{1.2}$ and $P^{1.6}$; the floor and endpoint errors in this choice are negligible. The exponential moment estimate for the tails is uniform in $A$ and so remains valid. Setting $\delta=(\log L)L^{-1/4}$, and using the dyadic first moment, gives
$$
\frac2X\sum_{X/2<n\le X}\left|\frac{B(n)}{\log X}-1\right|
 \ll \frac{\log L}{L^{1/4}}.
$$
This is an asymptotic rate; the implied constant and onset are unspecified.

This is an analytic proof using published theorems as inputs. It does not determine whether $B(n)=0$ for a single $n>24$.
