# How sparse could solutions of Erdős #647 be?

**Prior work.** Kenny Choi’s publicly dated manuscript gives the stronger upper bound $X\exp(-c\sqrt{\log X})$ for full candidates up to $X$. Its residue-count argument also applies in translated intervals. The derivation below records our independent route. Choi also uses short divisor counts, blocks of shifts and a probabilistic comparison. The bound for full candidates is already covered. [Kenny Choi, 29 November 2026, proof and arithmetic transfer](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L946-L1028)

Write $\tau(m)$ for the number of positive divisors of $m$. An integer $n$ passes the first $K$ tests if $n>K$ and $\tau(n-k)\le k+2$ for $1\le k\le K$. Every solution of the full problem above $K$ passes these tests. All logarithms below are natural. [Original question](https://www.erdosproblems.com/latex/647)

**Bound.** Put $K=\lfloor(\log X)^{1/4}\rfloor$ and $L=\log\log X$. For sufficiently large integral $X$, in **every interval of $X$ consecutive positive integers**, the number of $n>K$ passing these first $K$ tests is at most

$$X\exp\!\left(-\tfrac1{16}KL\right).$$

In particular, uniformly over the starting point of such an interval, the proportion that could satisfy the full problem decreases faster than every fixed power of $1/\log X$. This is an asymptotic upper bound. It allows infinitely many solutions and gives no explicit cutoff at which its numerical estimate becomes useful.

## Proof

Take $D=2\lceil 5KL\rceil$, and set $z=X^{1/(4D)}$. For each prime $K<p\le z$, mark the residues $1,\ldots,K$ modulo $p$. Let $V(n)$ count the primes for which $n$ lies in a marked residue. Each such prime divides one of the $K$ positive integers $n-k$ when $n>K$. A positive integer with $s$ distinct prime factors has at least $2^s$ divisors. Consequently, a passing integer satisfies

$$2^{V(n)}\le \prod_{k=1}^{K}\tau(n-k)\le (K+2)^K.$$

It remains to bound the average of $2^{-V(n)}$ over the $X$ integers in an arbitrary interval $I$. Let $Y_p$ be independent Bernoulli variables with success probabilities $K/p$, put $Y=\sum Y_p$, and let $\mu=\sum K/p$. Independence is used only to define this comparison model.

For any $j$ distinct primes in the chosen range, the Chinese remainder theorem gives $K^j$ marked residue classes modulo their product $q$. The number of $n\in I$ in their intersection differs from $X K^j/q$ by at most $K^j$. Averaging over $n$, then summing over the prime sets of size $j$, gives

$$\left|\mathbb E_n{V(n)\choose j}-\mathbb E{Y\choose j}\right|\le (Kz)^j/X.$$

Here the binomial moments at $j=0$ are both 1. For large $X$ we have $z\ge 2K$, and for $1\le j\le D$ the sum of these errors with weights $2^{-j}$ is $O(X^{-1/2})$ since $(Kz)^D\le z^{2D}=X^{1/2}$ and the geometric sum is bounded by twice its final term.

For any nonnegative integer $v$, the even and following odd truncations of $\sum_j(-1/2)^j{v\choose j}$ bound $2^{-v}$ from above and below. This follows from Taylor's formula for $(1-x)^v$ at $x=1/2$, including the case where the series has already terminated. Applying the upper truncation to $V$ and both truncations to $Y$ yields

$$\mathbb E_n 2^{-V(n)}
\le \mathbb E 2^{-Y}+
2^{-(D+1)}\mathbb E{Y\choose D+1}+O(X^{-1/2})
\le e^{-\mu/2}+\frac{(\mu/2)^{D+1}}{(D+1)!}+O(X^{-1/2}).$$

The last inequality uses $\prod_p(1-K/(2p))\le e^{-\mu/2}$ and the elementary symmetric sum bound $\mathbb E{Y\choose j}\le \mu^j/j!$. Mertens' reciprocal-prime estimate $\sum_{p\le u}1/p=\log\log u+O(1)$ now gives $\mu=(3/4+o(1))KL$. Indeed, $\log\log z=L-\log(4D)=(3/4+o(1))L$, and $\log\log K=o(L)$. Since $D\ge 10KL$ and $\mu\le KL$ for large $X$, the factorial bound $j!\ge(j/e)^j$ makes the second term at most $(e/20)^{D+1}$. [Mertens' reciprocal-prime theorem and proof](https://arxiv.org/abs/math/0504289)

For every passing integer, $(K+2)^K 2^{-V(n)}\ge 1$. Multiplying the expectation bound by $X(K+2)^K$ proves an upper bound of $X\exp\{(-1/8+o(1))KL\}$, since $\log(K+2)=(1/4+o(1))L$ and $KL=o(\log X)$. This implies the displayed bound. To count full solutions in $I$, add the at most $K$ omitted small integers. The estimates do not depend on the location of $I$.

## Comparison with prior work

Scott D. Hughes counts the same full candidates up to $X$, and reports an upper bound of $X\exp[-(\log\log X)^{2-o(1)}]$. His consolidation manuscript explains that the proof bounds the number of prime factors *with multiplicity* in the product of the first $H$ shifts by $H(H+3)/2$, using $\Omega(m)+1\le\tau(m)$. Both arguments use a growing number of shifts and an exponential moment. Here $2^{\omega(m)}\le\tau(m)$ gives a budget of order $K\log K$ for *distinct* primes, and restricting to primes larger than $K$ prevents any prime from being counted twice. [Hughes, §§1 and 3, pinned source](https://github.com/scottdhughes/erdos647-proof-chain/blob/be657cf1b89aebb98bbb8117f29c0456a8435ac6/paper/main.tex)

For full candidates up to $X$ this gives a stronger asymptotic upper bound than the specific one reported by Hughes, since $(\log X)^{1/4}\log\log X$ grows faster than $(\log\log X)^2$. The bound also holds in arbitrarily translated intervals and under only the first $K$ conditions. The comparison concerns a particular stated theorem. Historical priority is unestablished. This is a written proof with a separate mathematical audit. The full conjecture remains open.


## A larger range of exponents

The same argument works for $K=\lfloor(\log X)^\alpha\rfloor$ for any fixed $0<\alpha<\log 2/(1+\log 2)$. For each such $\alpha$ there is a positive constant $c_\alpha$ such that every interval of length $X$ contains at most $X\exp(-c_\alpha K\log\log X)$ integers $n>K$ passing the first $K$ tests, for sufficiently large $X$.

Replace $2^{-V}$ by $(1-\theta)^V$ for a fixed $0<\theta<1$, using Taylor's formula at $x=\theta$. Since passing implies $V\le K\log(K+2)/\log 2$, the logarithm of the comparison factor in the counting step is $(\alpha[-\log(1-\theta)]/\log 2+o(1))KL$. With the same $D,z$ the mean is $\mu=(1-\alpha+o(1))KL$. The independent model has expectation at most $e^{-\theta\mu}$ and the truncation error is at most $(e/10)^{D+1}$ for large $X$. Thus any fixed positive constant below

$$\theta(1-\alpha)-\frac{\alpha[-\log(1-\theta)]}{\log 2}$$

works. The derivative of this expression at $\theta=0$ is $1-\alpha-\alpha/\log 2>0$, giving the claimed range. For example, at $\alpha=1/3$, taking $\theta=1/4$ gives a coefficient greater than $0.028$, and $c_{1/3}=1/50$ works.
