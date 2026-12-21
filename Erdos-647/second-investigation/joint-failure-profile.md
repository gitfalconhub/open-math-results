# Locations and relative lengths of failed divisor tests

Let $n$ be uniform on the integers $X/2<n\le X$, with $X$ even. Write $P=\log X$, $L=\log\log X$, $a=2(\log 2)L$, and $s=(\log 2)\sqrt{2L}$. For each violating offset $1\le k<n$, so that $\tau(n-k)>k+2$, record
$$
 Z_k=\frac{\log k-a}{s},\qquad U_k=\frac{k}{\tau(n-k)}.
$$
If $B(n)$ is the number of such offsets and $B(n)>0$, give the observations equal mass $1/B(n)$. Their joint empirical cumulative distribution converges, uniformly in $z\in\mathbb R$ and $0\le u\le1$, in probability over $n$, to $u\Phi(z)$. Here $\Phi$ is the standard normal CDF. Thus a typical integer has both a normal logarithmic offset and a uniform relative position, independently in the limiting empirical distribution. Assign any probability law when $B(n)=0$, an event whose probability tends to zero.

We use the short-interval estimate (1) in the [normal-order proof](Normal-order.md) and the divisor-weighted Gaussian law verified in the [offset-distribution proof](Failure-locations.md). Their analytic inputs are Mangerel's short-interval theorem and Tenenbaum's corrected Corollaries 2.1 and 2.5. [Mangerel](https://link.springer.com/article/10.1007/s40687-023-00376-0) · [Tenenbaum](https://tenenb.perso.math.cnrs.fr/PPP/Wirsing-Halasz.pdf)

**Fixed rectangle.** Fix $z\in\mathbb R$ and $0<u\le1$, let $H=\lfloor e^{a+sz}\rfloor$, and write $C_{z,u}(n)$ for the number of violations with $k\le H$ and $k\le u\tau(n-k)$. We claim
$$
 \mathbb E\left|C_{z,u}(n)/P-u\Phi(z)\right|\longrightarrow0.
$$
The claim is immediate for $u=0$.

For the mean, set $r=\tau(m)$. At a fixed $m$, the number of allowed positive offsets, before cutting at either end of the dyadic interval, is
$$
 \max(0,\min(H,\lfloor ur\rfloor,r-3))=\min(H,ur)+O(1).
$$
The error is uniform because $ur\le r$. The dyadic boundary changes the normalized mean by $O(H^2/X)$, from at most $2H+O(1)$ possible values of $m$ with at most $H$ offsets each. Consequently the mean is the ordinary dyadic mean of $\min(H,u\tau(m))$, up to $O(1+H^2/X)$. The divisor-weighted Gaussian law at the threshold $\log(H/u)=a+sz+O_u(1)$ gives a main term $(u\Phi(z)+o(1))P$ from $\tau(m)\le H/u$. In the range $H/u<\tau(m)\le (H/u)e^{L^{1/4}}$ the normalized divisor weight is $o(1)$, since both standardized endpoints approach $z$. In the remaining range $H\le u\tau(m)e^{-L^{1/4}}$. These estimates prove the required mean.

For concentration retain the smooth translates $W_j$ of width $2\delta$ and the central indices $|j\delta-a|\le A\sqrt L+\delta$ in the normal-order proof. Write $D_j=e^{j\delta+\delta}$ and keep only $uD_j\le H$. Put $h_j=\lfloor u e^{j\delta-\delta}\rfloor-3$. On these bins $h_j=P^{2\log 2+o(1)}$, uniformly for fixed $u,A,\delta$. Every positive contribution on the right in
$$
 C_{z,u}(n)\ \ge\ \sum_j D_j^{-1}\!
  \sum_{n-h_j\le m<n}\tau(m)W_j(\log\tau(m))
$$
has $k=n-m\le H$ and $k+3\le u\tau(m)\le\tau(m)$, so it qualifies for both cuts. For each $m$ the total charge is at most one by the partition of unity and $\tau(m)\le D_j$. Replacing every short mean by its dyadic mean has total $L^1$ cost $O_{u,A,\delta}(P\log L/\sqrt L)=o(P)$, by the established interval estimate and Fourier inversion. Each coefficient $h_j/D_j=ue^{-2\delta}+o(1)$ uniformly over these bins. All partition terms touching
$$
 a-A\sqrt L+2\delta\ \le\ \log\tau(m)\ \le\ \log(H/u)-2\delta
$$
are retained if $A>|z|(\log2)\sqrt{2}+2$ and $X$ is large. Therefore the resulting deterministic sum divided by $P$ has liminf at least $ue^{-2\delta}[\Phi(z)-\Phi(-A/((\log2)\sqrt2))]$. Send $A\to\infty$ and $\delta\downarrow0$ after $X\to\infty$. The deficient part of $C_{z,u}/P$ about $u\Phi(z)$ then tends to zero in mean. The first moment supplies the excess part.

**All rectangles.** Divide the fixed-rectangle count by $B(n)$ and use $B(n)/P\to1$ in probability. Fix a finite grid of $u$ values in $[0,1]$ and of $z$ values between Gaussian lower and upper tail quantiles. Monotonicity in both coordinates sandwiches every interior rectangle between nearby grid rectangles. For $z$ below the lower tail the marginal mass is small. Above the upper tail, changing $z$ can add at most the upper marginal tail, already controlled by the grid at $u=1$ together with total mass one. A union bound over the finite grid and then a refined grid prove the stated supremum convergence. One may center and scale with $\log\log n$ in place of $L$, since the affine changes converge uniformly to the identity on compact standardized intervals and the two marginal tails are tight.

This consequence concerns the distribution among failures at typical integers. It neither supplies an integer with zero failures nor establishes priority over all prior literature.
