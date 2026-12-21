# A boundary test for normalized matching of ordered set partitions

An ordered partition of $[n]$ is a list of nonempty disjoint blocks with union $[n]$. A refinement splits blocks into consecutive subblocks. Giovanni Rossi asks whether every antichain has size at most $\max_k k! S(n,k)$. Left to Solve records this as mo-515645. [MathOverflow question 515645](https://mathoverflow.net/questions/515645) · [Left to Solve](https://lefttosolve.com/p/mo-515645)

Rossi’s Theorem 1.1 proves ordinary Hall matching outside a small window near the maximum rank. His §6 question 2 asks for the pairs of ranks having the **normalized matching property**. He reports failure at ranks 2 and 3 for $12\le n\le45$, with similar finite experiments for the next ranks. Lluis Eriksson subsequently reported a singleton obstruction in a larger sublinear range than the elementary estimate below. The [linear-range argument](uniform-ranks.md) uses families selected by a specified cut. Ranks count blocks. [Rossi, 25 November 2026, §§5–6](https://arxiv.org/html/2611.34537#S6)

**Theorem.** For all sufficiently large $n$, normalized matching fails between ranks $k$ and $k+1$ for every integer
$$
             2\le k\le n/(10\,000\log n).
$$
For $k=2$, it holds precisely for $3\le n\le11$ and fails for every $n\ge12$. The logarithm is natural. The constant 10,000 is a convenient choice. These are results on the normalized matching question. Near $0.7213n$, where an ordinary Hall obstruction could settle the Sperner question, the theorem gives no conclusion.

## One cut detects a decrease in probability

Call $s\in\{1,\ldots,n-1\}$ a boundary when some initial list of blocks has total size $s$. This event is preserved by refinement. A normalized matching would couple uniform ordered partitions at the two ranks so that the upper rank refines the lower one. Consequently every boundary event would have probability at least as high at the finer rank. Equivalently, apply normalized Hall directly to the set of rank-$k$ partitions with that boundary. Its neighbor set is contained in the corresponding event at rank $k+1$.

For rank $r$, assign the $n$ labelled objects independently and uniformly to $r$ bins and condition on all bins being nonempty. These surjections are equiprobable. Before conditioning, the cumulative size at the $j$th bin is binomial $\operatorname{Bin}(n,j/r)$. The probability that at least one bin is empty is at most $r e^{-n/r}$. For any event, moving between the conditioned and unconditioned laws changes its probability by at most this quantity, since their total variation equals the probability of an empty bin. Define the unconditioned event by the existence of at least one cut with that cumulative size; multiple occurrences are harmless.

Write $\lambda=n/k$ and use $s=\lceil\lambda+2\sqrt\lambda\rceil$. Our range gives $\lambda\ge 10\,000\log n$; also $k\ge2$, so $s<n$ and $s\le 7\lambda/6$ for sufficiently large $n$, uniformly. Write $B(p)=\Pr(\operatorname{Bin}(n,p)=s)$, $p_1=1/k$, $p_2=1/(k+1)$. We have
$$
 B(p_1)\gg 1/\sqrt\lambda .
$$
For example, put $u=s/n$. Stirling gives $B(u)\gg [nu(1-u)]^{-1/2}\gg\lambda^{-1/2}$. The ratio $B(p_1)/B(u)=e^{-nD(u\|p_1)}$, where $D$ is binary relative entropy. Using $\log x\le x-1$ gives $D(u\|p_1)\le (u-p_1)^2/[p_1(1-p_1)]$; its product with $n$ is bounded by an absolute constant here.

Because $(\log B)'=(s-np)/(p(1-p))$, integration from $p_2$ to $p_1$ gives
$$
 \log(B(p_1)/B(p_2))
 \ge (s-\lambda)\log(1+1/k)\gg\sqrt\lambda/k .
$$
Thus $B(p_1)-B(p_2)\gg\min(\lambda^{-1/2},1/k)\gg 1/n$, uniformly. At level $k$ the unconditioned boundary event contains the first-cut event, hence has probability at least $B(p_1)$. At level $k+1$, every other cut has binomial mean $\mu=jn/(k+1)\ge4\lambda/3$, since $j\ge2$ and $k\ge2$. We have $s\le7\mu/8$, so by the standard binomial Chernoff bound its point probability is at most $e^{-\mu/128}\le e^{-\lambda/96}$. A union bound gives an upper bound $B(p_2)+ne^{-\lambda/96}$ at the finer rank. Conditioning costs at most $2n e^{-2\lambda/3}$ in the comparison because $n/(k+1)\ge2\lambda/3$. Both errors are $o(1/n)$ uniformly. The positively signed first-cut difference survives and contradicts normalized matching.

## The exact transition at two blocks

At rank two the probability a given $s$ is a boundary is $\binom ns/(2^n-2)$. At rank three either the first block has size $s$, or the first two have total size $s$. Counting surjections gives the probability
$$
 \binom ns\frac{2^s+2^{n-s}-4}{3^n-3\cdot2^n+3}.
$$
For $s=\lfloor n/2\rfloor$ the ratio of the finer to the coarser probabilities is
$$
 R_n=\frac{(2^n-2)(2^{\lfloor n/2\rfloor}+2^{\lceil n/2\rceil}-4)}
             {3^n-3\cdot 2^n+3}.
$$
It is strictly below one for both $n=12,13$ by direct evaluation. Also $R_{n+2}<R_n$ for every $n\ge12$. Indeed the first numerator factor grows by $4+6/(2^n-2)<4.01$; writing $H=2^{\lfloor n/2\rfloor}+2^{\lceil n/2\rceil}\ge128$, its second factor grows by $2+4/(H-4)<2.04$. The denominator grows by more than 9, since subtracting nine times its value at $n$ from its value at $n+2$ gives $15\cdot2^n-24>0$. This proves failure for every $n\ge12$.

For $3\le n\le11$ the companion exact integer max-flow verifier finds a normalized matching, consistent with Rossi’s finite checks. Each composition of $n$ is identified by its proper cumulative boundary subset. Relabeling acts transitively on every composition type, with orbit size $w(a)=n!/\prod_i a_i!$. Connect types across consecutive levels when the finer mask has one additional cut. Scale the left supply to $w(a)N_{k+1}$ and the right demand to $w(b)N_k$, where $N_k=k!S(n,k)$. A flow of value $N_kN_{k+1}$ certifies normalized matching. Any such flow lifts by distributing each orbit-to-orbit flow uniformly among all the compatible labelled edges. Transitivity within each orbit makes the resulting marginal uniform. The program uses Python integers for every capacity and computes the full target for each stated positive case.

For $n=12$, the coarse/fine probabilities at $s=6$ are $462/2047$ and $868/3933$; for $n=13$, they are $22/105$ and $4136/20125$. The companion code also finds single-boundary failures at $n=21,29,38,47,55$ for $k=3,4,5,6,7$, respectively. Other obstructions can occur earlier, as Rossi's experiments show.

## Finite checks

Run `python3 normalized_rank.py` in the directory containing that file and `prefix_hall.py`. An independent test of the original Sperner question maximized a proposed antichain over all monotone events in the first ten boundary positions by a maximum-closure computation. The command `python3 prefix_hall.py 500 10 90` checked the 90 adjacent rank pairs closest to equal size after scaling the relative discrepancy by $n$, across $16\le n\le500$. No tested antichain exceeded the largest level. This test restricts the family of antichains. The all-$n$ Sperner question remains open.
