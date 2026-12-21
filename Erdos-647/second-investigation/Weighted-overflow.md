# A uniform density bound from individual divisor-count violations

**Prior work.** Kenny Choi’s publicly dated manuscript gives the stronger upper bound $X\exp(-c\sqrt{\log X})$ for full candidates up to $X$. Its residue-count argument also applies in translated intervals. The derivation below records our independent route. Choi also uses short divisor counts, blocks of shifts and a probabilistic comparison. The bound for full candidates is already covered. [Kenny Choi, 29 November 2026, proof and arithmetic transfer](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L946-L1028)

Let $X$ be a positive integer, $L=\log\log X$, $c_0=\log 2$, and $K=\lfloor(\log X)^{c_0}\rfloor$. All asymptotics are for $X\to\infty$, and all logarithms are natural. There is an absolute $c>0$ such that in every interval of $X$ consecutive positive integers the number of $n>K$ satisfying $\tau(n-k)\le k+2$ for **each** $1\le k\le K$ is at most

$$X\exp\left(-c\frac{\sqrt{\log X}}{(\log\log X)^{1/2}}\right).$$

Every solution of Erdős #647 greater than $K$ satisfies these inequalities. The result allows infinitely many solutions. The argument below proves the bound and does not establish historical priority. [Original problem](https://www.erdosproblems.com/647)

## 1. Marks and their comparison process

Write $T=e^{L/2}/L^{1/2}$. Fix a large absolute number $A\ge 1$, chosen at the end. Take an even $J=2\lceil AT/2\rceil$, an integer $D=\lceil100JL\rceil$, and $z=X^{1/(4D)}$. Asymptotically $K<J^2$, $J<K$, and $z$ exceeds every fixed power of $K$.

Set $Y=\lfloor K^{1/4}\rfloor$ and $Q=\operatorname{lcm}(1,\ldots,Y)$. We first condition on the residue class $n\bmod Q$. There are $X/Q+O(1)$ integers of each class in the interval. As $\log Q\le Y\log Y=o(\log X)$, this is $X^{1-o(1)}$, uniformly over the classes. The estimates below hold in each class, and hence also in their actual mixture.

Use the disjoint dyadic sets of shifts $I_b=\{k\in\mathbb N: K/2^{b+1}<k\le K/2^b\}$, for $0\le b\le \lfloor\sqrt L\rfloor$. Write $U_b=K/2^b$ and $m_b=|I_b|=U_b/2+O(1)$. Uniformly over this range $m_b\gg K2^{-\sqrt L}\gg Y^2$.

For any integer $n$ in a fixed class, let $w_k=\sum_{d\le Y,\ d\mid n-k}1$. It depends only on the class and $k$. Write $\mathbb E_b$ for the uniform average over $k\in I_b$. Counting one residue class modulo each $d$ gives

$$\mathbb E_b w_k=\sum_{d\le Y}1/d+O(Y/m_b)\asymp L.$$

Likewise,

$$\mathbb E_b w_k^2\le\sum_{a,b\le Y}\frac{\gcd(a,b)}{ab}+O(Y^2/m_b)\ll L^3.$$

In fact the double sum is at most $\sum_{h\le Y}h^{-1}(\sum_{u\le Y/h}1/u)^2$, by $\gcd(a,b)\le\sum_{h\mid a,\ h\mid b}h$. Put $M=L^4$ and $s_k=\lfloor\log_2\min(w_k,M)\rfloor$. Since $0\le w-\min(w,M)\le w^2/M$, taking averages shows that

$$s_k=O(\log L),\qquad a_0 L\le m_b^{-1}\sum_{k\in I_b}2^{s_k}\le b_0 L$$

for absolute positive $a_0,b_0$, uniformly in the class and the block. For $n>K$, every one of the $w_k$ small divisors can be multiplied independently by the subset-products of distinct prime divisors larger than $K$ that divide $n-k$. All products are distinct by unique factorization. Thus $m$ such large primes give $\tau(n-k)\ge w_k2^m\ge2^{s_k+m}$.

For an integer $n$ uniform in this class within the interval, mark a prime $K<p\le z$ with color $k$ if $n\equiv k\pmod p$ and $1\le k\le K$. Colors are mutually exclusive at a prime. In the comparison process the different primes act independently. At $p$ each color has probability $1/p$, and no mark has probability $1-K/p$.

Set $r=\lfloor\log(K+2)/c_0\rfloor+1=L+O(1)$ and $r_b=\lfloor\log(U_b+2)/c_0\rfloor+1=r-b+O(1)$, with absolute uniform error. A color $k\in I_b$ is called overfull if it has at least $r_b-s_k$ marked primes. Only these blocks are tested. Let $B$ count their overfull colors. For $n>K$, such a color $k$ gives $\tau(n-k)\ge2^{r_b}>U_b+2\ge k+2$. Passing all the tests requires $B=0$.

## 2. The chance that a fixed color is overfull in the comparison process

For one color the marks are independent Bernoulli variables with probabilities $1/p$. Set $H=\sum_{K<p\le z}1/p$ and $S=\sum_{K<p\le z}1/(p-1)=H+O(1/K)$. Mertens' reciprocal-prime estimate gives

$$H=\log\log z-\log\log K+O(1)=L/2-\tfrac32\log L-\log A+O(1).$$

Indeed, $\log(4D)=L/2+\tfrac12\log L+\log A+O(1)$, and $\log\log K=\log L+O(1)$. The constants in the additive errors are absolute once $X$ is sufficiently large for the fixed $A$. [Mertens' theorem and proof](https://arxiv.org/abs/math/0504289)

Let $Z$ be the number of marks of this color, $w_p=1/(p-1)$, and $e_m$ their elementary symmetric sum. Then $\Pr(Z=m)=\prod(1-1/p)e_m(w)$, with the product $\exp(-H+O(1/K))$. To estimate $e_r$, choose $r$ independent primes with weights $w_p/S$. The probability that a pair repeats is $O(r^2\max w_p/S)=O(L/K)$ by the union bound. Consequently $e_r(w)=(1+o(1))S^r/r!$. Since $(m+1)e_{m+1}\le Se_m$ and $S/r\to1/2$, successive terms past $r$ have ratio at most $3/5$ for large $X$. Writing $u=\Pr(Z\ge r)$ gives

$$\log u=-H+r\log(H/r)+r-\tfrac12\log r+O(1).$$

For clarity, set $H=L/2+v$ and $r=L+d$, with $v=-\tfrac32\log L-\log A+O(1)$ and $d=O(1)$. Taylor expansion gives

$$-H+r\log(H/r)+r=(1/2-\log2)L+v-d\log2+O((1+v^2)/L).$$

The last error tends to zero for each fixed $A$. In particular $u\asymp e^{(1/2-\log2)L}L^{-2}/A$ with absolute comparison constants once $X$ is sufficiently large for the fixed $A$.

For a tested color $k\in I_b$ let $h=r-r_b+s_k=b+s_k+O(1)$ and $u_k=\Pr(Z\ge r-h)$. We have $0\le h\le \sqrt L+O(\log L)$. The elementary symmetric-sum estimate at $r-h$ and $r$ gives, uniformly in this range,

$$\frac{\Pr(Z=r-h)}{\Pr(Z=r)}=(1+o(1))\prod_{j=0}^{h-1}\frac{r-j}{H}\asymp 2^h.$$

Indeed $r=L+O(1)$, $H=L/2+O_A(\log L)$, and the difference between the logarithm of the product and $h\log 2$ is $O(h^2/L)+O_A(h\log L/L)=O(1)$ with an absolute final bound once $X$ is sufficiently large depending on $A$. The first term need not tend to zero at the outermost block. Successive term ratios are at most $3/5$ throughout both tails, so $u_k\asymp 2^b2^{s_k}u$. By the block average in Section 1, each block contributes

$$\sum_{k\in I_b}u_k\asymp m_b2^b L u\asymp K L u.$$

There are $\lfloor\sqrt L\rfloor+1$ blocks. Thus $\lambda=\sum_{b}\sum_{k\in I_b}u_k\asymp KL^{3/2}u$. Equivalently, with absolute positive constants $a,b'$, we have

$$aT/A\le \lambda\le b'T/A$$

for every fixed $A\ge1$ and sufficiently large $X$ depending on $A$. In particular one may choose $A$ so large that $J\ge 4e\lambda$.

## 3. Comparison bounds for many colors

For every subset of $j$ distinct colors, the probability they are all overfull is at most the product of their respective $u_k$. Similarly the probability that all tested colors are below their respective thresholds is at most $\prod_k(1-u_k)\le e^{-\lambda}$. Here is an elementary proof of both comparisons. Expose the vector of prime indicators for a single specified color. Its coordinates are independent. Conditional on this vector, marks at the remaining primes are still independent. Changing a coordinate from 0 to 1 disables that prime for all other colors; coupling the remaining assignments otherwise identically shows the conditional probability that a chosen set of other colors are all overfull is decreasing in the exposed vector. The event that the exposed color is overfull is increasing. On a product of Bernoulli measures, an increasing and a decreasing function have nonpositive covariance, by conditioning successively on one coordinate. Applying this fact and iterating proves the first comparison. For events below the respective thresholds, the two monotonicities reverse and give the second comparison.

## 4. Local transfer of any event involving at most $J$ colors

Fix a subset of $j\le J$ colors and an indicator $f$ of the colored marks within this subset. Let $H_*$ denote the resulting finite set of colored primes, and $V=|H_*|$. For a compatible subset $E$ (a prime has at most one color), put $a_E=\sum_{U\subseteq E}(-1)^{|E|-|U|}f(U)$, so $|a_E|\le2^{|E|}$. Define $G(H_*)=\sum_{E\subseteq H_*,\ |E|\le D}a_E$. Möbius inversion gives $G=f$ for $V\le D$. When $V>D$, the inequality $\binom Vh\le\binom VD\binom Dh$ for $h\le D$ gives

$$|f(H_*)-G(H_*)|\le(1+3^D)\binom VD.$$

For each $E$ of size $h$, its occurrence among the integers of a fixed class modulo $Q$ is one residue class on their progression indices modulo the product of its $h$ primes. This uses $p>K>Y$ and $\gcd(p,Q)=1$. Its conditional probability differs from the model's probability by at most $1/X_*$, where $X_*=X/Q+O(1)=X^{1-o(1)}$ is the actual class size. There are at most $(jz)^h$ such $E$. Consequently

$$|\mathbb E_I G-\mathbb E_M G|\le X_*^{-1}\sum_{h=1}^D(2jz)^h,$$

where $I$ denotes the interval and $M$ the comparison model. The same intersection calculation gives

$$\mathbb E_I\binom VD\le\mathbb E_M\binom VD+(jz)^D/X_*,\qquad \mathbb E_M\binom VD\le(jH)^D/D!.$$

With $j\le J$, $H\le L$ and $D\ge100JL$, the factorial contribution to both tails is $O((3e/100)^D)$. All arithmetic remainder terms, including the factor $1+3^D$, are $O(X^{-1/2})$, since $X_*=X^{1-o(1)}$, $z^D=X^{1/4}$ and $D\log(6J)=o(\log X)$. Thus every such $f$, uniformly over the chosen colors, transfers with error $O(e^{-2D}+X^{-1/2})$. This step compares only the colors actually present in one term of the next inclusion–exclusion sum.

## 5. Inclusion–exclusion over overfull colors

For even $J$, the Bonferroni upper bound for $\Pr_I(B=0)$ uses the terms $\sum_{j=0}^J(-1)^j\mathbb E_I\binom Bj$. Each binomial moment is a sum over color subsets of size $j$ of the all-overfull probability, so Section 4 compares the whole truncated sum with its model analogue with total error at most

$$\left(\sum_{j=0}^J\binom Kj\right)O(e^{-2D}+X^{-1/2})=O(e^{-D}+X^{-1/3}).$$

Here $\log(\sum_{j\le J}\binom Kj)\le \log(J+1)+J\log K\le 2JL$ for large $X$. The model's even truncation exceeds its zero probability by at most its last term, by the odd truncation at $J-1$. Section 3 gives

$$\mathbb E_M\binom BJ\le\sum_{|S|=J}\prod_{k\in S}u_k\le\lambda^J/J!\le(e\lambda/J)^J\le4^{-J}.$$

Combining these estimates yields $\Pr_I(B=0)\le e^{-\lambda}+4^{-J}+O(e^{-D}+X^{-1/3})\le e^{-cT}$ for a positive absolute $c$ and sufficiently large $X$. The estimate is uniform over the classes modulo $Q$. Averaging with their true interval frequencies and then multiplying by $X$ proves the bound. For full solutions in the interval one may additionally include at most $K$ integers with $n\le K$, which is negligible compared with this upper bound.
