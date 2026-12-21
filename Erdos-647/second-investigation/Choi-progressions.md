# Small values of the Erdős–Selfridge divisor obstruction on arithmetic progressions

Let τ be the positive divisor count and let F(n)=max_{1≤k<n}(τ(n−k)−k) for integers n≥2. A #647 candidate has F(n)≤2. Kenny Choi’s manuscript gives a square-root exponential upper bound for the corresponding count up to x, with a growing threshold. The corollary below adapts his proof to consecutive terms of an arithmetic progression. It relies on the manuscript’s interpolation and second-moment estimates. We make no priority claim. [Choi’s theorem and scope, pinned source](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L148-L200)

**Corollary.** Fix A>0. There are constants c_A, b_A, C_A>0 and an integer H_A such that for every integer H≥H_A, every integer d with 1≤d≤exp((log H)^A), every a∈ℤ, and every interval J of H consecutive integer indices, write n_m=a+dm. For each real threshold

    2 ≤ T ≤ b_A (log H)^(log 2) / (log log H)^(2 log 2),

the number of m∈J with n_m≥2 and F(n_m)≤T is at most

    C_A H exp(−c_A √(log H)).

All logarithms are natural. There is no bound on a or on the magnitudes of the positive n_m. Constants depend only on A. In particular d=1 covers every translated interval of length H.

### Retaining enough prime divisors

Put L=log H. First work with integers R in ½ log L≤R≤log L, so that uniform estimates in this range can be established before choosing the final R. In Choi’s notation put h=⌊√R⌋, V=2^(R+h), D=2^(⌊R/2⌋−1), and Q=lcm(1,…,D). In particular log(V²) is between positive absolute multiples of log L. Use precisely Choi’s shifts and small-divisor thresholds. His certificate holds for every n>V, uniformly for 2≤T≤2^R−2; using any subset of the large primes preserves it. His small-divisor bound holds for each class of n modulo Q. [Certificate and parameters](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L202-L300)

Discard the primes dividing d. With w=L^(A+3), one has w>V² throughout this range of R for all sufficiently large H. The omitted mass over all primes p>V² dividing d is bounded uniformly. For V²<p≤w, Mertens’ reciprocal-prime estimate gives at most log(log w / log(V²))+O(1)=O_A(1). For p>w, use

    Σ_{p|d, p>w} 1/p ≤ log d / (w log w) ≤ L^A/(w log w).

Replacing 1/p by 1/(p−V) changes the total by O(1/V), since the corresponding sum over all p>V² has this bound. This also covers d=1.

Let y be the first retained prime for which the sum λ of 1/(p−V) over the retained primes V²<p≤y reaches R/2. It exists by divergence of the reciprocal-prime sum; its overshoot is o(1). Mertens’ estimate and the omitted-mass bound give

    log log y − log log(V²) = R/2 + O_A(1),
    log y ≍_A R exp(R/2).

Partition the retained primes from largest to smallest by Choi’s cumulative-mass cuts. The resulting block masses lie in [1/2,1], and there are ≍R blocks. For the ith block’s largest prime y_i, the preceding i blocks have retained mass at least i/2. The full sum over all primes between y_i and y is at least this mass. Hence log y_i ≤ C exp(−i/2) log y, with an absolute C. These are exactly the endpoint and block estimates used in the coefficient bound. [Prime-block construction and inequalities (2)–(3)](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L363-L415)

### Counting in the progression

For a fixed compatible class c modulo Q, the retained primes all satisfy p>V² and p∤dQ. Thus n_m has independent uniform residues at these primes under the finite Chinese-remainder model conditional on c. The hit probabilities V/p, block masses and Poisson domination obey Choi’s bounds. The same polynomial U_c is 1 on target values n_m>V and satisfies the uniform mean-square bound E(U_c²)≪exp(−bG_R), where b>0 is absolute and G_R=γR exp(R/2) for an absolute γ>0. Its expanded coefficient norm B satisfies log B=O_A(R²e^R), by the block estimate above and Choi’s bound on its degree. [Interpolation assumptions](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L540-L587) · [CRT domination and second moment](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L705-L896) · [Coefficient bound](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L898-L945)

Write g=gcd(d,Q). There are exactly Q/g compatible classes c modulo Q, namely those satisfying c≡a mod g. For each, the condition a+dm≡c mod Q specifies a single class of m modulo Q/g. Every nonzero monomial in U_c² specifies a single class modulo a squarefree product q of retained primes (including q=1). Its intersection with the class at Q therefore specifies one class of m modulo (Q/g)q. Let J′ be the set of m∈J with n_m>V. It is an interval, possibly empty. The count in this residue class differs from |J′|/((Q/g)q) by at most one, regardless of a. Summing coefficient discrepancies and then summing over compatible c gives

    #{m∈J : n_m≥2, F(n_m)≤T}
       ≤ V + O(H exp(−b G_R)) + (Q/g)B.

At most V indices have 2≤n_m≤V because d≥1 makes the sampled integers distinct. This transfer changes only the progression count in Choi’s argument. [Original transfer and its elementary discrepancy bound](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L947-L976)

Finally log Q≤D log D implies log(QB)≤M_A R²e^R for a constant M_A throughout the preliminary R range. Choose R=⌊log L−2log log L−K_A⌋ for a sufficiently large fixed K_A, so that M_A R²e^R≤L/2. This R belongs to the preliminary range for all sufficiently large H. Now QB≤H^(1/2), G_R≍_A√L, and 2^R≍_A L^(log 2)/(log L)^(2 log 2). Choose b_A small enough to ensure T≤2^R−2. Both H^(1/2) and V=exp(O(log L)) are absorbed by the asserted upper bound. [Choi’s original scale choice](https://github.com/debussie/erdos647-small-values/blob/5c8228c5c3cd50afc32bab908c847e833f34bb85/research/Proof.tex#L978-L1032)

An independent internal review checked the prime removal, enlarged endpoint y, block estimates, order of parameter selection, and the count of compatible residue classes. This review covers the adaptation; the probabilistic estimates it invokes remain those of Choi’s manuscript.
