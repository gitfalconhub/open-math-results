# An independent model for the #647 violation count

The arithmetic count is $B(n)=\#\{1\le k<n:\tau(n-k)>k+2\}$.
Write $D_X=\{X/2+1,\ldots,X\}$ for even $X$, $t=\log X$,
and $M$ for a uniform integer in $D_X$. For the model take independent
copies $M_k$ of $M$, and set
$$
 p_k=\Pr(\tau(M)>k+2),\qquad
 T_X=\sum_{k\ge1}{\bf1}_{\tau(M_k)>k+2}.
$$
For each $X$ the sum effectively has finite support.

## Distribution of the independent sum

Layer-cake counting and the divisor summatory formula give
$$
 \mu_X=\sum_{k\ge1}p_k=\mathbb E(\tau(M)-3)_+=t+O(1).
$$
For an independent copy $M'$, the same identity gives
$$
 0\le\sum_k p_k^2
 =\mathbb E(\min(\tau(M),\tau(M'))-3)_+
 \le(\mathbb E\sqrt{\tau(M)})^2\ll t^{2\sqrt2-2}.
$$
Here $\mathbb E\tau(M)^q\ll_q t^{2^q-1}$ for fixed $q>0$:
apply Shiu's bound for nonnegative multiplicative functions to
$\tau^q$ on the dyadic interval, using its value $2^q$ at primes.
[Shiu's theorem, as stated in Mangerel, Lemma 3.2](https://arxiv.org/html/2108.11401#S3)

Hence $\operatorname{Var}(T_X)=\mu_X-\sum p_k^2\sim\log X$;
independent bounded summands then give
$(T_X-\mu_X)/\sqrt{\log X}\Rightarrow N(0,1)$.
The Barbour–Hall bound even gives
$$
 d_{\rm TV}(\mathcal L(T_X),{\rm Poisson}(\mu_X))
 \le \frac{1-e^{-\mu_X}}{\mu_X}\sum_kp_k^2
 \ll t^{-(3-2\sqrt2)} .
$$
This is an absolute distance estimate for the whole distribution. It does
not give a relative asymptotic for the model's very small probability of
zero successes. [Barbour and Hall, *On the rate of Poisson convergence*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-rate-of-poisson-convergence/CE857B754E93AEEFA388082A313F340D)

## A whole-vector coupling is impossible

Consider the offsets $I=[\lceil t^{5/4}\rceil,\lfloor t^{3/2}\rfloor]$.
Their expected independent count is $(1+o(1))t$. Indeed, the omitted
lower contribution is, up to a rounding constant,
$$
 \mathbb E\min(t^{5/4},\tau(M))
 \le t^{1/8}\mathbb E\tau(M)^{9/10}
 \ll t^{1/8+2^{9/10}-1}=o(t).
$$
The upper contribution is at most a constant times
$$
 t^{-3/20}\mathbb E\tau(M)^{11/10}
 \ll t^{2^{11/10}-1-3/20}=o(t).
$$
The two exponents are about 0.9911 and 0.9935. For every $k\in I$,
Markov gives $p_k\ll t^{-1/4}$. The variance of the independent count
in $I$ is at most its mean, hence with probability $1-o(1)$ that
vector has at least $t/2$ ones. Every particular binary pattern with
that many ones has probability at most $(Ct^{-1/4})^{\lfloor t/2\rfloor}$.

As $n$ runs over $D_X$, the arithmetic threshold vector
$({\bf1}_{\tau(n-k)>k+2})_{k\in I}$ has at most $X$ different
patterns. Consequently, the probability in the independent model of the
entire arithmetic support is bounded by
$$
 o(1)+X(Ct^{-1/4})^{\lfloor t/2\rfloor}=o(1),
$$
whereas it is exactly one in the arithmetic law. **The total variation
distance between the two vectors tends to one.** This remains true for
the product law using the exact marginal probability of each actual
shift: translating $D_X$ by $k$ changes a marginal by $O(k/X)$;
coupling coordinate by coordinate changes the product law by
$O(t^3/X)$.

This result concerns the complete vector. Applying the summation map can
remove all differences detected by the support calculation. In particular
it leaves the real variance and a possible real scalar central limit theorem
undecided. For the real variance the exact pairwise covariance sum is an
additional term; control of higher dependencies would also be needed for
a distributional transfer.

## Comparison with prior sources

Kenny Choi explicitly distinguishes the exact finite-window mean coverage
from a product of independent shift marginals used as a heuristic for
zero coverage. The cited passage does not assert a variance or Gaussian
law for $B(n)$. Choi's rigorous typical-scale result concerns the maximum
of $\tau(n-k)-k$. [Choi's coverage discussion, lines 3154–3188](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L3154-L3188)

Cinna Davis's proof concerns $g(n)=\#\{m\le n:m+\omega(m)>n\}$ with
distinct prime factors. There the window has $O(\log\log X)$ shifts;
independent Poisson variables approximate a truncated prime-incidence
vector in total variation. Davis obtains Gaussian fluctuations of $g$
at the fourth root of $\log\log X$ and a variance asymptotic. The contrast
of window sizes matters even for threshold bits, as the support argument
above shows. These are separate arithmetic statistics. [Davis, §§2–5](https://itsdavis.com/solved-conjectures/results/pomerance-sarkozy-fluctuations/proof/)

The toy scalar law and support obstruction were not found explicitly
stated for this divisor statistic in the primary sources checked. No
claim of historical priority or arithmetic fluctuation law is made here.
