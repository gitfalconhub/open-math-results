# Failure of normalized matching throughout an initial linear range

**Theorem.** Put $c=(1-e^{-17/2})/(17/2)=0.1176231213\ldots$. For all sufficiently large $n$ and every integer $2\le k\le cn$, the normalized matching property fails between the ranks with $k$ and $k+1$ blocks in the ordered partition poset. An increasing event involving a single specified boundary suffices for each pair. The separately proved $k=2$ threshold is exact. The original maximum-antichain question remains unresolved by this theorem. [Original question](https://mathoverflow.net/questions/515645/is-the-poset-of-ordered-partitions-fubini-poset-sperner-maximum-antichains-in) · [Rossi's normalized matching question](https://arxiv.org/html/2611.34537#S6)

Use the notation and coefficient calculation of [the fixed linear interval proof](linear-ranks.md). The [elementary low-rank estimate](ordered-partitions.md) already proves the range $k\le n/(10\,000\log n)$. Assume for the rest of the proof that $n/(10\,000\log n)\le k\le cn$. The two saddle parameters $t,t'$ belong to $k,k+1$ respectively, so $t>t'$ and $17/2\le t\le n/k\le 10\,000\log n$.

## A positive derivative at every needed parameter

For $17/2\le t\le101$, the finite rational certificate below shows that at least one integer $s\le102$ has $F_s'(t)>0$. Therefore the maximum of these finitely many derivatives is bounded away from zero throughout this compact interval. Select a maximizing $s$ for each $t$. Uniform continuity supplies the same positive lower bound, reduced by one half, throughout $[t',t]$ for large $n$, even at the endpoints. Indeed $t-t'=O(1/n)$ in this compact range.

For $t\ge101$, take $s=\lceil t+\sqrt t\rceil$. Uniformly in our range,
$$
 t-t'\asymp t^2/n=O((\log n)^2/n)=o(1),
$$
by differentiating $k/n=\alpha(t)=(1-e^{-t})/t$. For large $n$ and $t'\le x\le t$ this implies $x\ge100$ and $x+\sqrt x\le s\le x+3\sqrt x$. In the expression for the derivative divided by $(1-e^{-x})x^s e^{-x}/s!$, the term indexed by $r=1$ is at least $1/\sqrt x$. The total possible negative part from $r\ge2$ is at most
$$
 \sum_{r\ge2}r^{s+1}e^{-(r-1)x}
 \le\sum_{r\ge2}\exp(-(r-1)x/16)
 <1/(2\sqrt x).
$$
Here $\log r\le(r-1)\log2$, and $(s+1)\log2\le15x/16$ for $x\ge100$ since $s+1\le x+3\sqrt{x}+1$. The final elementary exponential bound holds at 100 and improves thereafter. Stirling's formula gives $e^{-x}x^s/s!\gg1/\sqrt x$, uniformly within three standard deviations of $x$. Thus $F_s'(x)\gg 1/t$ throughout $[t',t]$. Combining both ranges yields
$$
                    F_s(t)-F_s(t')\gg t/n\asymp 1/k.           \tag{2}
$$

## Uniformity of the coefficient asymptotic

In the current range $k\gg n/\log n$, $17/2\le t\ll\log n$, $s\ll\log n$. Formula (1) of the fixed-interval proof still applies with remainder $O((\log n)^{C} k^{-3/2})$ for an absolute constant $C$, and $|A_s(t)|+|A_s'(t)|\ll(\log n)^C$. We provide the uniform bounds used in that proof.

For $z=te^u$, $|u|\le1/10$, the identity
$$
 \log b(te^u)=te^u+\log(1-e^{-te^u})
$$
gives $D^j\log b(t)=O_j(t)$ for every fixed $j\ge1$, including on a smaller complex neighborhood by Cauchy's estimate. The variance is bounded away from zero and $D^2\log b(t)\asymp t$ for $t\ge8$. This follows directly by differentiating $t/(1-e^{-t})$; the variance equals $t[1-(1+t)e^{-t}]/(1-e^{-t})^2$.

The normalized characteristic function $b(te^{i\theta})/b(t)$ has modulus at most $e^{-c_1\theta^2}$ throughout $|\theta|\le\pi$, uniformly for $t\ge8$. For small absolute $|\theta|$, expand its log modulus as $-D^2\log b(t)\,\theta^2/2+O(t\theta^4)$, using the preceding analytic bounds. On the remaining arc, use $(e^{-t(1-\cos\theta)}+e^{-t})/(1-e^{-t})$ as an upper bound for large $t$, and strict aperiodicity plus compactness for the bounded $t$ left over. In the numerator each summand carries at least $k-s$ copies of the characteristic function, and the sum of its nonnegative prefactors is $F_s(t)\le1$, the probability of ever reaching $s$ in the renewal process. Thus the arc $|\theta|>k^{-1/2}\log n$ costs less than every inverse power of $n$, uniformly, both for numerator and denominator.

On $|u|\le (\log n)^{-3}$, each summand of $F_s(te^u)$ is at most its positive real-axis magnitude times $e^{O((s+st)|u|)}$. This uses the uniform bound on $D\log b$ and the positive coefficient representation. Its sum is uniformly bounded. Cauchy's estimates thus bound every fixed derivative of $F_s(te^u)$ on the half-sized disk by a fixed power of $\log n$. The central arc is inside this disk. Repeating the Taylor computation of the fixed-interval proof with $x=\sqrt k\theta$, $|x|\le\log n$, accumulates at most fixed powers of $\log n$ in the relative remainder, including the Gaussian normalization $\sqrt{D^2\log b(t)}$. Its denominator is uniformly positive to leading order. These estimates prove the claimed remainder and, by the expression for $A_s$, its derivative bound.

For the chosen $s$, the difference between the two correction terms is $O((\log n)^C/k^2)$, enlarging $C$ using $t-t'\ll (\log n)/k$. Both remainders are $o(1/k)$. By (2), $P_{n,k}(s)>P_{n,k+1}(s)$. This contradicts the necessary monotonicity of boundary probability under normalized matching.

## Finite certificates on $[17/2,101]$

On an interval $[a,b]$, choose $s$ with $1<m=s/b<2$, and compute a positive rational $E<e^a$. The normalized derivative is bounded below by
$$
 m-1-(2-m)2^s/E-\frac{100}{99}(3-m)3^s/E^2
$$
whenever $2(4/3)^s/E<1/100$. Indeed the losses for terms $r\ge3$ are at most $(r-m)r^s/E^{r-1}$, with successive ratios less than $1/100$. The verified intervals, listed as consecutive right endpoints with the corresponding $s$, begin at 9 and are
$$
\begin{array}{c|rrrrrrrr}
 b&9.1&9.2&9.35&9.5&9.65&9.9&10.2&10.55\\
 s&11&11&11&11&11&12&12&12\\
 b&11&11.55&12.3&13.25&14.45&16&18.05&20.8\\
 s&13&13&14&15&16&18&20&22\\
 b&24.55&29.65&36.7&46.5&60.25&79.7&101\\
 s&26&31&38&48&62&81&102
\end{array}
$$
Every decimal here is an exact rational. The checker uses $E=(\sum_{i=0}^{13}1/i!)^{\lfloor a\rfloor}(\sum_{i=0}^{10}(a-\lfloor a\rfloor)^i/i!)$. The Python standard-library command `python3 derivative_cert.py` verifies the strict inequalities and continuous coverage using exact fractions.

On $[17/2,9]$, subdivide into 500 closed intervals of width $1/1000$. The same inequalities, with $s=10$ or $s=11$, cover every interval. The companion program checks each rational endpoint pair. The first successful boundary is 10 on 333 intervals and 11 on the remaining 167. Run `python3 extend_derivative.py`.
