# Residues of the preceding integers in failed divisor tests

Fix an integer $q\ge1$. Let $n$ be uniform on the integer dyadic interval $X/2<n\le X$. Write $P=\log X$, $L=\log\log X$, $a=2(\log2)L$, and $s=(\log2)\sqrt{2L}$. For each failed test $k$, put $m=n-k$ and record
$$
 Z=(\log k-a)/s,\qquad U=k/\tau(m),\qquad R=m\bmod q.
$$
Each of the $B(n)=\#\{1\le k<n:\tau(n-k)>k+2\}$ observations receives equal weight. Assign any probability distribution if $B(n)=0$, whose probability tends to zero by the [normal-order theorem](Normal-order.md).

**Result.** In probability over $n$, the empirical joint law tends to independent marginals, a standard normal for $Z$, the uniform law on $[0,1]$ for $U$, and the law of the product of two independent uniform residues modulo $q$ for $R$. In detail let
$$
 c_q(r)=q^{-2}\#\{(b,c)\bmod q: bc\equiv r\pmod q\}.
$$
For a typical $n$, the empirical mass of $Z\le z,\ U\le u,\ R=r$ differs from $\Phi(z)u c_q(r)$ by a quantity tending to zero in probability, uniformly over real $z$, $0\le u\le1$, and $r\bmod q$. All constants and uniformity below allow dependence on the **fixed** modulus. No a priori independence of divisibility events at shifted integers is assumed.

## 1. The long-interval residue weight

For fixed residues $b,c$, the hyperbola method gives
$$
 \#\{x,y\ge1:xy\le V,\ x\equiv b,\ y\equiv c\pmod q\}
   =\frac{V\log V}{q^2}+O_q(V).
$$
Indeed, summing over $x\le\sqrt V$ in its residue gives $Vq^{-1}\sum_{x\le\sqrt V,\ x\equiv b(q)}x^{-1}+O(\sqrt V)$, and the harmonic sum is $(2q)^{-1}\log V+O_q(1)$. Interchanging the factors supplies the second half and the overlap is $O(V)$. Summing over residue pairs with product $r$ and subtracting the formulas at $V=X$ and $V=X/2$ yields
$$
 M_X[\tau(m)1_{m\equiv r(q)}]=c_q(r)P+O_q(1),
 \qquad M_X f=(2/X)\sum_{X/2<m\le X}f(m).
 \tag{1}
$$
All the weights are positive, since $(1,r)$ is admissible. For $q=p^e$, the numerator of $c_q(r)$ is $(v+1)\varphi(p^e)$ if $v=v_p(r)<e$, and $p^e+e\varphi(p^e)$ when $r=0$. This follows by fixing the valuation of the first factor. The Chinese remainder theorem multiplies these local probabilities over prime-power factors of $q$.

## 2. Short means in any residue class

Take a representative $0\le r<q$. Set $g=\gcd(r,q),\ Q=q/g,\ b=r/g$, so $m\equiv r\bmod q$ is equivalent to $m=gj$ and $j\equiv b\bmod Q$. Here $(b,Q)=1$; for $Q=1$ the single character is identically one. Put
$$
 D_g(j)=\tau(gj)/\tau(g),\qquad
 f_{t,\chi}(j)=D_g(j)^{1+it}\chi(j).
$$
The functions are multiplicative, since if $p^v\parallel g$ then $D_g(p^e)=(v+e+1)/(v+1)$. In particular $D_g\le\tau$, and at $p\nmid q$ we have $f_{t,\chi}(p)=2e^{i\theta}\chi(p)$ with $\theta=t\log2\bmod 2\pi$. Character orthogonality expresses the original weight as the finite sum of these functions on the multiples of $g$, with coefficients $\tau(g)^{1+it}\overline{\chi(b)}/\varphi(Q)$.

Write $Y=X/g,\ P_Y=\log Y,\ L_Y=\log\log Y$. For any fixed $\eta>0, C>1+\eta$, any $P_Y^{1+\eta}\le h'\le P_Y^C$, and every $t$, these functions satisfy the untwisted estimate
$$
 \left\|(h')^{-1}\sum_{x-h'<j\le x} f_{t,\chi}(j)-M_Y f_{t,\chi}\right\|_
 {L^2([Y/2,Y],2dx/Y)}
 \ll_{q,\eta,C} P_Y\frac{\log L_Y}{L_Y}.
 \tag{2}
$$
For nonprincipal $\chi$ we also have
$$
 \sup_{t\in\mathbb R}|M_Y f_{t,\chi}|\ll_q P_Y L_Y^{-4}.
 \tag{3}
$$

Here are the details of the arithmetic input. In Mangerel's class $\mathcal M(Y;A,B,C_0)$ use $(2,2,1)$. Prime absolute values equal two outside the fixed finite exceptional set, so the prime mass condition holds for $z_0>q$, or throughout with a $q$-dependent constant. Both Euler products $H$ and $\mathcal P_f$ are comparable to $P_Y$, uniformly in $t$. The theorem gives (2) about a twisted center with $\beta\in[-Y,Y]$ minimizing the prime distance, and provides a separation estimate about $\beta$. Fix $0<\sigma<\frac23(1-2/\pi)$. [Mangerel, preprint equations (6)–(11) and Corollary 1.8](https://arxiv.org/html/2108.11401#S1.SS4) · [Journal Theorem 1.7 and equations (1.8)–(1.9)](https://link.springer.com/article/10.1007/s40687-023-00376-0)

For the principal character at $|\theta|\le\theta_0$, fix $\theta_0>0$ with $2(1-\cos\theta_0)<\sigma/4$. The distance at frequency zero is at most $\sigma L_Y/4+O_q(1)$. Mangerel's separation at zero gives $|\beta|\le P_Y^{-2/3}$ for large $Y$. The phases in the twisted center therefore differ from one in the quotient $(u/j)^{i\beta}$ by $O(|\beta|)$, uniformly for $Y/2<j\le Y$ and $x-h'<u\le x$. Replacing the center by the ordinary long mean costs $O_q(P_Y^{1/3})$.

For nonprincipal $\chi$ at any angle and for principal $\chi$ away from zero, the prime distance satisfies, uniformly for $|v|\le2Y$,
$$
 \sum_{p\le Y}\frac{|f_{t,\chi}(p)|-
       \Re(f_{t,\chi}(p)p^{-iv})}{p}\gg_q L_Y.                 \tag{4}
$$
At $|v|\le P_Y^{-1/2}$ restrict to $p\nmid q,\ p\le\exp(P_Y^{1/4})$, where all the phases $p^{-iv}=1+O(P_Y^{-1/4})$. These primes have reciprocal mass $L_Y/4+O_q(1)$. For a nonprincipal character their character-weighted reciprocal sum is $O_q(1)$ by Mertens' theorem for reduced residue classes and orthogonality. For the principal character, $1-\cos\theta$ is bounded below away from its zero. These give (4) in the small range. [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

When $P_Y^{-1/2}<|v|\le2Y$, let $e\le\varphi(Q)$ denote the order of the character, using $e=1$ if principal. Choose a fixed large integer $C_1$ and use Dirichlet approximation on $e\theta/(2\pi)$ to get $K=e h$, $1\le h\le C_1$, with $|1-e^{iK\theta}|\le 2\pi/C_1$. Mangerel's separation estimate for the **nonnegative** divisor function at scale $2e C_1Y$, with minimizing frequency zero, yields
$$
 \sum_{p\le Y,\ p\nmid q}\frac{|1-p^{-iKv}|^2}{p}
    \ge (\sigma/2)L_Y-O_q(1).
$$
The omitted primes above $Y$ and the finitely many exceptions cost $O_q(1)$. For all remaining primes, $\chi(p)^K=1$. By the triangle inequality in weighted $\ell^2$ and $|1-w^K|\le K|1-w|$ on the unit circle, the square root of the last prime sum is at most
$$
 (2\pi/C_1)\Bigl(\sum_{p\le Y}p^{-1}\Bigr)^{1/2}
  +K\left(\sum_{p\le Y,p\nmid q}
     |1-e^{i\theta}\chi(p)p^{-iv}|^2/p\right)^{1/2}.
$$
Taking $C_1$ large first proves (4). On $p\nmid q$ the squared norm in its second term is exactly the summand of the distance in (4).

Apply Tenenbaum's corrected Corollary 2.1 to $f_{t,\chi}$ and $f_{t,\chi}(j)j^{-i\beta}$ with majorant $D_g(j)1_{(j,Q)=1}$, at both $Y$ and $Y/2$, taking its parameter $T=L_Y^8$. The prime-power condition follows from $D_g\le\tau$; the sum of $(a+1)(a\log p)^2/p^a$ over all primes and $a\ge2$ converges. The prime reciprocal lower bound for the majorant holds by Mertens outside finitely many primes. Every tested frequency, after reinstating $\beta$, has modulus $\le2Y$. In each endpoint estimate the distance minimum is $\gg_q L_Y$ by (4), at a cost $O(1)$ to remove $Y/2<p\le Y$. The ratio of the summatory mean to the mean of the majorant is $O_q(L_Y^{-4})$. Subtracting endpoints now bounds both ordinary and twisted dyadic means by $O_q(P_Y L_Y^{-4})$. The multiplier of the twisted mean has modulus at most one. This proves (2), and (3) for every nonprincipal character. [Tenenbaum, corrected Corollary 2.1, p. 6](https://tenenb.perso.math.cnrs.fr/PPP/Wirsing-Halasz.pdf#page=6)

For the integer reindexing take $2q\mid X$ and choose every bin length $h$ to be a multiple of $q$, so $h'=h/g$ is integral and $Y$ is even. For each $X/2<n\le X$, the original short interval $n-h\le gj<n$ becomes $\ell-h'<j\le\ell$ with $\ell=\lfloor(n-1)/g\rfloor$. Each integer $Y/2\le\ell<Y$ occurs exactly $g$ times; the short sum is constant as its real upper endpoint varies over $[\ell,\ell+1)$. The factor $1/h$ in the original mean contributes $1/g$ times the $j$-mean. The same factor relates the corresponding long means. Character orthogonality and (2) thus give the original short-interval estimate for the weight $1_{m\equiv r(q)}\tau(m)^{1+it}$, uniformly in $t$.

## 3. The residue-restricted Gaussian law under divisor weighting

On the $j$-interval, use the principal weight
$R_g(j)=D_g(j)1_{(j,Q)=1}$ and additive function $G(j)=\log D_g(j)$. Tenenbaum's corrected Corollary 2.5 applies. Its prime centering and variance are $a+O_q(1)$ and $s^2+O_q(1)$, since $R_g(p)=2,\ G(p)=\log 2$ except at finitely many primes and $\log\log Y=L+o(1)$. Its smallness parameter can be chosen $O_q(L^{-1/2})$, and its required sum over higher prime powers is bounded by $\sum_{p,\nu\ge2}(\nu+1)\log(\nu+1)/p^\nu<\infty$. The uniform positive lower bound on $R_g(p)$ among large primes also holds. Adding $\log\tau(g)$ converts $G$ to $\log\tau(gj)$, a negligible fixed shift on this scale. Subtraction of the weighted estimates at $Y$ and $Y/2$ is valid: the summatory weight is $O_q(YP)$, the endpoint centers and scales differ by $o(1)$, and the dyadic principal mass is of order $P$. The last fact follows already from (1), orthogonality, and (3) at $t=0$. [Tenenbaum, corrected Corollary 2.5, p. 9](https://tenenb.perso.math.cnrs.fr/PPP/Wirsing-Halasz.pdf#page=9)

To impose the exact residue, take characteristic functions of $(\log\tau(m)-a)/s$ under the **positive** measure proportional to $\tau(m)1_{m\equiv r(q)}$ in the dyadic interval. In the orthogonality expansion at a fixed frequency $\xi$, use (3) at $t=\xi/s$. All nonprincipal terms are $o_q(P)$, even after multiplication by the fixed-modulus coefficients. The principal term tends, after normalization, to $e^{-\xi^2/2}$ by the preceding weighted Gaussian law, and its normalization is correct by (3) at zero and (1). Lévy's continuity theorem now gives
$$
 P^{-1}M_X\big[\tau(m)1_{m\equiv r(q)}
        1_{\log\tau(m)\le a+sz+o(\sqrt L)}\big]\longrightarrow c_q(r)\Phi(z)
 \tag{5}
$$
for every fixed $z$.

## 4. Passing from long means to individual integers

For fixed $z$ and $0<u\le1$, put $H=\lfloor e^{a+sz}\rfloor$, and let $C_r(n;z,u)$ count failed tests with $k\le H,\ k\le u\tau(m),\ m\equiv r\bmod q$. For $u=0$ it vanishes. Double counting gives its dyadic mean as
$$
 M_X\bigl[1_{m\equiv r(q)}\min(H,u\tau(m))\bigr]+O(1+H^2/X).
$$
For each $m$ the exact admissible length is $\max(0,\min(H,\lfloor u\tau(m)\rfloor,\tau(m)-3))$, within three of the minimum above. The endpoints can affect $O(H)$ integers by at most $H$ each. By (5), divisor values at most $H/u$ supply $(u c_q(r)\Phi(z)+o(1))P$. Those between $H/u$ and $(H/u)e^{L^{1/4}}$ have total divisor weight $o(P)$, since both standardized endpoints converge to $z$. For larger values $H\le u\tau(m)e^{-L^{1/4}}$, so their contribution is also $o(P)$.

For concentration use the smooth logarithmic partition $W_j$ of mesh $\delta$ and the central bins from the [unmarked joint proof](joint-failure-profile.md). Keep $uD_j\le H$, where $D_j=e^{j\delta+\delta}$, and replace the original short length by
$$
 h_j=q\left\lfloor(\lfloor ue^{j\delta-\delta}\rfloor-3)/q\right\rfloor .
$$
This rounds down by at most $q-1$, and $h_j/D_j=ue^{-2\delta}+o(1)$ as before. The sum of the short weighted expressions
$$
 \sum_jD_j^{-1}\sum_{n-h_j\le m<n}
   \tau(m) 1_{m\equiv r(q)} W_j(\log\tau(m))
$$
charges each counted violation by at most one and is therefore bounded above by $C_r(n;z,u)$. The marked version of (2), Fourier inversion and the common Fourier $L^1$ norm of the translates show that replacing every length-normalized short mean by its marked long mean costs $O_{A,\delta,q}(P\log L/\sqrt L)=o(P)$ in total mean absolute deviation for the retained $O_{A,\delta}(\sqrt L)$ bins. Formula (5) then proves that the limiting normalized mean of the lower approximation is at least
$$
 ue^{-2\delta}c_q(r)\,[\Phi(z)-\Phi(-A/((\log2)\sqrt2))].
$$
Here $A>|z|(\log2)\sqrt2+2$ is fixed before $X\to\infty$. Send $A\to\infty$ and $\delta\downarrow0$. Together with the exact mean this gives
$$
 \mathbb E\big|C_r(n;z,u)/P-u c_q(r)\Phi(z)\big|\to0.
$$
The unrestricted normal order $B(n)/P\to1$ in probability supplies the random denominator. A finite grid in the two continuous variables, the normal marginal tails, monotonicity, and the finite number of residues give the stated uniform convergence. The restriction $2q\mid X$ can be removed by passing to the closest such endpoint: the two sampling intervals differ in $O(q)$ integers, and the normalization of $Z$ changes by $o(1)$ uniformly on compact standardized ranges. The tails are tight. For the fixed-rectangle $L^1$ claim after an endpoint change, each discrepant integer contributes at most $H$, and a small shift of the standardized cutoff is handled by sandwiching between two fixed nearby $z$'s. The same dyadic reasoning replaces $\log\log X$ by $\log\log n$.

Since each fixed class of $n\bmod q$ has positive density, the convergence in probability also holds upon conditioning on that class. For example, modulo two the preceding integer $m$ is even for a limiting three quarters of the failures and odd for one quarter. For an even $n$ these translate to even and odd offsets respectively; for an odd $n$ the two offset parities are interchanged. The statement concerns typical integers and leaves open the possibility of a zero-failure integer beyond 24. Historical priority has not been established for this marked statement.
