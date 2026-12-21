# The distribution of offset sizes among violations

Let $n$ be uniform on $X/2<n\le X$ with $X$ an even integer,
$L=\log\log X$, $a=2(\log2)L$, and $d=(\log2)\sqrt{2L}$.
Write $B(n;H)=\#\{1\le k<n:k\le H,\ \tau(n-k)>k+2\}$;
write $B(n)$ without a cutoff and $\Phi$ for the standard normal CDF.
The previous mean-absolute-deviation proof also gives, for every fixed real $z$,
$$
   \mathbb E_{X/2<n\le X}
    \left|\frac{B(n;\lfloor e^{a+zd}\rfloor)}{\log X}-\Phi(z)\right|
       \longrightarrow0.
   \tag{1}
$$
In particular the median scale for the natural logarithm of a violating
offset is $2(\log2)L+o(\sqrt L)$, in probability over $n$.

**Weighted Gaussian input.** Tenenbaum's corrected Corollary 2.5 applies
to the nonnegative multiplicative $r=\tau$ and additive $g=\log\tau$:
$r(p)=2$, $g(p)=\log2$; the required prime-power sum is bounded by
$\sum_p\sum_{\nu\ge2}(\nu+1)\log(\nu+1)/p^\nu<\infty$.
The corrected class condition holds by the prime-power estimate in
[the short-interval lemma](Untwisting.md). The centering and scale
in that corollary are $a+O(1)$ and $\sqrt{d^2+O(1)}$.
Take its smallness parameter a fixed constant times $L^{-1/2}$.
Its error tends to zero. Subtracting the summatory formulas for $X$
and $X/2$, on which the centers differ by $o(1)$, gives
$$
  \frac{M_X(\tau\,1_{\log\tau\le a+zd})}{\log X}\longrightarrow\Phi(z),
  \qquad M_X f=(2/X)\sum_{X/2<m\le X}f(m).
$$
The same conclusion holds if $a+zd$ is perturbed by $o(\sqrt L)$,
by sandwiching and continuity. [Tenenbaum, Corollary 2.5, p. 9](https://tenenb.perso.math.cnrs.fr/PPP/Wirsing-Halasz.pdf#page=9)

**Mean.** Fix $H=\lfloor e^{a+zd}\rfloor$. Counting ordered pairs
$(m,k)$, where $n=m+k$ and $1\le k\le H$, gives
$$
  \mathbb E B(n;H)=M_X\min\{H,(\tau-3)_+\}+O(H^2/X).
$$
Only $O(H)$ integers $m$ near the two dyadic endpoints can introduce
the boundary error. Replacing the positive part by $\tau$ under
the minimum costs $O(1)$. Compare $\min(H,\tau)$ with
$\tau\,1_{\tau\le H}$. For $H<\tau\le He^{L^{1/4}}$ the weighted
Gaussian input gives aggregate $o(\log X)$. For $\tau>He^{L^{1/4}}$
we have $H\le\tau e^{-L^{1/4}}$; their aggregate contribution
is $o(\log X)$ as well. Thus $\mathbb E B(n;H)/\log X\to\Phi(z)$.

**Lower approximation.** Use the smooth partition $W_j$, bounds
$D_j=e^{j\delta+\delta}$, lengths $h_j=\lfloor e^{j\delta-\delta}\rfloor-3$,
and fixed parameters $A,\delta$ of [the normal-order proof](Normal-order.md).
Keep the central bins whose $D_j\le H$. Every counted offset satisfies
$k\le h_j\le H$; the sum still charges each witness by at most one.
Take $A>|z|(\log 2)\sqrt{2}+2$. Every logarithmic value
$$
     a-A\sqrt L+2\delta\ \le s\ \le \log H-2\delta
$$
then lies in the portion covered by all its partition terms. The uniform
short-interval estimate bounds the normalized mean absolute error of the
weighted lower approximation by $O_{A,\delta}(\log L/\sqrt L)$.
Its deterministic normalized mean is at least
$$
   (e^{-2\delta}-o(1))
       [\,\Phi(z)-\Phi(-A/((\log2)\sqrt2))+o(1)\,].
$$
Sending $X\to\infty$, then $A\to\infty$ and $\delta\to0$, shows
$\mathbb E(\Phi(z)-B(n;H)/\log X)_+\to0$.
Together with the mean this proves (1).

**Empirical distribution.** Since $B(n)/\log X\to1$ in probability,
the preceding CDF normalized instead by $B(n)$ converges in probability
to $\Phi(z)$. The null event $B(n)=0$ in the limit can be assigned
any CDF. For every tolerance fix finitely many real Gaussian quantiles,
including endpoints in the two tails. Monotonicity between adjacent
quantiles and (1) at the grid points show that the supremum of the CDF
error over all real $z$ tends to zero in probability. Replacing
$\log\log X$ by $\log\log n$ affects the center and scale by $o(1)$
on each dyadic block and gives the same conclusion. This describes a
typical integer and does not force a witness for every large integer.
