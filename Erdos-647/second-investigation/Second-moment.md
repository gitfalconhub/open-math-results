# Arithmetic second moment of the number of failed divisor inequalities

For $X$ a sufficiently large integer let $P=\log X$, $L=\log\log X$, and let the average and norm be over integers $X/2<n\le X$. With $B(n)=\#\{1\le k<n:\tau(n-k)>k+2\}$, the following estimate holds
$$
\left\|\frac{B(n)}P-1\right\|_2
\ll (\log L)L^{-1/4}.
$$
This is an upper bound on fluctuations. In particular the arithmetic second moment is $P^2(1+o(1))$ and the centered second moment is $O(P^2(\log L)^2/\sqrt L)$. The argument uses the existing uniform complex-power short-interval estimate from the [normal-order proof](Normal-order.md) and [untwisting lemma](Untwisting.md) and Mangerel’s theorem for positive real powers. [Mangerel, §1.4](https://arxiv.org/html/2108.11401#S1.SS4)

## Positive real powers at all required lengths

For integer $h$ write $A_h f(n)=h^{-1}\sum_{n-h\le m<n}f(m)$. Uniformly for $0.9\le w\le1.1$, the positive multiplicative functions $f=\tau^w$ satisfy Mangerel's conditions with the fixed parameters $A_0=1,B_0=3,C_0=2$. Indeed $1\le f(p)=2^w<3$ and $\tau^w\le d_3^2$. The minimizing frequency is zero. The two Euler products are, uniformly,
$$
H(f;X)\asymp P^{(2^w-1)^2},\qquad
\mathcal P_f(X)\asymp P^{2^w-1}.
$$
For $h\ge10H(f;X)$, $h\le X/10$, Corollary 1.8 and its long-mean estimate (Remark 1.9, or Shiu) give
$$
\|A_h(\tau^w)\|_2\ll P^{2^w-1}.
\tag{1}
$$
For even $X$ the discrete short sum is constant on every cell $[n-1,n)$ of the original continuous average. For odd $X$ its first cell contributes half its length, giving at most a factor 2 on the squared norm. Using the uniform probability on the actual number of integer centers in place of $2/X$ only changes this comparison by $1+O(1/X)$.

## Off-central tails

Put $a=2(\log 2)L$, $v=L^{-1/2}$, $A=4\log L$, and $H_\pm=\exp(a\pm A\sqrt L)$. Counts with $\tau(n-k)<H_-$ are bounded by the count of all violations at $k\le H_-$. In a block $D<k\le2D$, each violation has $\tau(n-k)>D$. Thus its count is at most
$$
D^{-w}\sum_{n-\lceil2D\rceil\le m<n}\tau(m)^w.
$$
For $D\gg1$, (1) bounds its norm by $O(D^{1-w}P^{2^w-1})$ whenever the length condition holds. Partial end blocks and ceilings only alter constants.

* For $k\ll P^{0.9}$ use the deterministic bound $O(P^{0.9})$.
* For $P^{0.9}\ll D\ll P^{1.2}$, take $w=0.9$. Here $(2^{0.9}-1)^2<0.751$, so all lengths are admissible. Geometrically summing $D^{0.1}$ gives a norm $\ll P^{2^{0.9}-1+0.12}$, with exponent less than $0.987$.
* For $P^{1.2}\ll D\le H_-$ take $w=1-v$. Now $(2^w-1)^2=1+O(v)$ and the relevant lengths exceed the required threshold by a power of $P$. The sum of $D^v$ over dyadic blocks is $O(v^{-1}H_-^v)$. Taylor expansion gives $H_-^vP^{2^{1-v}-1}\ll Pe^{-A}$, since the linear term in $(2^{1-v}-2)L$ is $-va$, and $v^2L=1$.
* For $\tau(n-k)>H_+$ and $k\le H_+$, the count is at most $H_+^{-1-v}\sum_{n-\lceil H_+\rceil\le m<n}\tau(m)^{1+v}$. Its norm is $\ll H_+^{-v}P^{2^{1+v}-1}\ll Pe^{-A}$.
* For $k>H_+$, all violations are covered by dyadic blocks $D=2^jH_+$ with $w=1+v$. Their norms sum to $\ll v^{-1}Pe^{-A}$ by a decreasing geometric series. The number of blocks itself may be of order $\log X$; the factor $v^{-1}$ comes from the sum of their weights. The elementary bound $\tau(m)\ll m^{1/8}$ ensures all violations have $k\le X^{1/4}$ for large $X$. Hence every block used has $\lceil2D\rceil\le 2X^{1/4}+1<X/10$.

Together the norm of the off-central contribution is $O(P^{0.987}+P\sqrt L e^{-A})$.

## Central sandwich

Take the smooth partition $W_j(t)=W(t/\delta-j)$, with support $|t-j\delta|\le\delta$. Its Fourier $L^1$ norms are bounded independently of $j,\delta$. Keep $|j\delta-a|\le A\sqrt L+\delta$, so that the full partition is retained whenever $H_-\le\tau(m)\le H_+$. Put $d_j^\pm=e^{j\delta\pm\delta}$, $h_j^-=\lfloor d_j^-\rfloor-3$, and $h_j^+=\lceil d_j^+\rceil$.

The lower sum $\sum_j(d_j^+)^{-1}h_j^- A_{h_j^-}(\tau W_j(\log\tau))$ never exceeds $B(n)$. The upper sum $\sum_j(d_j^-)^{-1}h_j^+ A_{h_j^+}(\tau W_j(\log\tau))$ dominates every central violation, since $k<\tau\le d_j^+$ and $\tau/d_j^-\ge1$ on that bin. Add the off-central count to this upper sum. These inequalities are pointwise; double counting in the upper bound is harmless.

All $h_j^\pm=P^{2\log2+o(1)}$ uniformly, inside $[P^{1.2},P^{1.6}]$. The existing untwisted estimate $\|A_h(\tau^{1+it})-M_X(\tau^{1+it})\|_2\ll P\log L/L$ and Fourier inversion apply to both sums. There are $O(A\sqrt L/\delta)$ bins, so replacing the short means costs $O(PA\log L/(\delta\sqrt L))$ in norm. Floors and ceilings perturb the length coefficients $e^{\mp2\delta}$ by $O(P^{-1.2})$, uniformly after increasing $X$ if necessary. The deterministic upper sum is at most $(e^{2\delta}+O(P^{-1.2}))(P+O(1))$. The lower sum is at least $(e^{-2\delta}-O(P^{-1.2}))(P-O(Pe^{-A})-O(1))$, because the dyadic $\tau$-weight outside the central range is $O(Pe^{-A})$ by the same $1\pm v$ moments. These deterministic estimates use the ordinary divisor summatory formula.

The positive and negative parts about $P$ are separately bounded by the respective sandwich errors. Choosing $\delta=(\log L)L^{-1/4}$ proves the rate above. This also shows uniform integrability of $(B/P)^2$; any previously established convergence in probability for marked counts bounded by $B/P$, or their uniform CDF discrepancy bounded by $1+B/P$, upgrades to convergence in mean square.
