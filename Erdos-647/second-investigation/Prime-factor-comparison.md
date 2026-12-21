# The square-root fluctuation question for the prime-divisor barrier count

Erdős, Pomerance and Sárközy define $g(n)=\#\{1\le m\le n:m+\omega(m)>n\}$, where $\omega$ counts **distinct** prime factors. The summation on printed page 5 includes $m=n$. Removing it subtracts exactly one for every $n>1$. Their Theorem 3.2 proves normal order $\log\log n$, and the subsequent discussion on printed page 6 asks whether the deviations have a nondegenerate normal law at scale $\sqrt{\log\log n}$ or tend to zero on a set of density one. [1987 original, printed pp. 5–6](https://www.renyi.hu/~p_erdos/1987-15.pdf#page=5)

**Prior result.** On 24 November 2026, Cinna Davis publicly posted a proof of a stronger result, a Gaussian limit at scale $(\log\log n)^{1/4}$ with variance $1/\sqrt\pi$, and matching second-moment asymptotics. It settles the density-one prediction. The source lists an internal review and describes the scope of its Lean verification. Those formal checks were not rerun here. The short proof below derives the density-one prediction directly from two journal theorems and identifies the contributions that cancel at the square-root scale. [Original version, commit 76b0113](https://github.com/1337isnot1337/solved-conjectures/blob/76b01138eadfe1236e54f052e8d7fc0cb3a1ef9f/results/pomerance-sarkozy-fluctuations/PROOF.md) · [Current proof](https://itsdavis.com/solved-conjectures/results/pomerance-sarkozy-fluctuations/proof/) · [Verification scope](https://itsdavis.com/solved-conjectures/results/pomerance-sarkozy-fluctuations/audit/)

## A proof from the short-interval Erdős–Kac theorem

Take $n$ uniformly in the integers $X<n\le2X$ with $X$ a large integer. Put $L=\log\log X$, $s=\sqrt L$. Comparing the actual count with the deterministic step $0\le k<L$, let
$$
 D_-(n)=\#\{0\le k<L:\omega(n-k)\le k\},\qquad
 D_+(n)=\#\{L\le k<n:\omega(n-k)>k\}.
$$
Then $g(n)=\lceil L\rceil-D_-(n)+D_+(n)$ exactly. We show that each of $D_-/s,D_+/s$ tends in $L^1$ to $1/\sqrt{2\pi}$.

**Central offsets.** Fix $A>0$ and partition $[-A,0]$ and $[0,A]$ into finitely many intervals of length at most $\delta$. Consider one interval $[a,b)$ and its integer offsets $J=\{k:L+as\le k<L+bs\}$. Its cardinality $h=(b-a)s+O(1)$ tends to infinity. The values $n-k$ for $k\in J$ occupy a single consecutive integer interval of length $h$. For any real threshold $t$, the proportion of these integers with $\omega(n-k)\le L+ts$ tends in probability to $\Phi(t)$ by Goudout's Theorem 1. The interval's initial endpoint is a translate of $n$ by $O_A(L)$. Discarding $O_A(L)$ edge centers puts that endpoint in the theorem's range $[X,2X]$. Since $h$ is integral, its counting function is constant on each unit interval of real starting points, so an exceptional set of measure $o(X)$ gives $o(X)$ exceptional integer starts. Boundedness also gives convergence in $L^1$. All the finitely many intervals and endpoint thresholds can be used together. [Goudout, Acta Arithmetica 182 (2018), Theorem 1](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/182/2/111401/theoreme-d-erdos-kac-dans-presque-tous-les-petits-intervalles) · [Author’s preprint, p. 2](https://arxiv.org/pdf/1603.05809#page=2)

For $k\in J$, the event $\omega(n-k)\le k$ is sandwiched between the same events with thresholds $L+as$ and $L+bs$. Use complements for $D_+$. Multiplying by $h/s$ and summing produces upper and lower Riemann sums. With $X\to\infty$ first and then $\delta\to0$, the central contributions to $D_-/s,D_+/s$ tend in $L^1$, respectively, to
$$
 \int_{-A}^{0}\Phi(t)\,dt,\qquad \int_0^A(1-\Phi(t))\,dt.
$$
The two constants are equal by symmetry.

**Both tails.** Turán's second-moment bound gives
$$
 \sum_{m\le2X}(\omega(m)-L)^2\ll XL.
$$
Indeed the conventional center $\log\log (2X)$ differs from $L$ by $O(1/\log X)$. For each integer offset $k$ with $|k-L|\ge As$, every disagreement with the step requires $n-k\ge1$ and $|\omega(n-k)-L|\ge |k-L|$. Translation maps the admissible $n-k$ into $[1,2X]$, so the probability of that disagreement is at most $CL/(k-L)^2$, uniformly even for large $k$. The sum over both tails is $O(L/(As))=O(s/A)$ for fixed $A\ge1$ and large $X$. This controls the omitted counts in mean. [Turán, On a Theorem of Hardy and Ramanujan (1934)](https://doi.org/10.1112/jlms/s1-9.4.274)

Letting $A\to\infty$, the two limits equal $\mathbb E[Z_+]=1/\sqrt{2\pi}$ for a standard normal $Z$. Subtraction in the exact identity gives
$$
 \frac1X\sum_{X<n\le2X}\frac{|g(n)-L|}{\sqrt L}\longrightarrow0.
$$
The center and scale can be replaced by $\log\log n$ and $\sqrt{\log\log n}$, since the difference of the centers is uniformly $O(1/\log X)$ on each dyadic interval. Markov's inequality, followed by dyadic decomposition, gives natural density zero for the integers exceeding each fixed positive tolerance in normalized absolute error. For completeness, choose increasing $N_j$ such that for all $x\ge N_j$ the exceptional fraction at tolerance $1/j$ is at most $1/j$. Retain in $[N_j,N_{j+1})$ only those integers with error at most $1/j$. For any $x$ in this block, all removed integers up to $x$, apart from an initial finite set, exceed $1/j$. The retained set thus has density one and the normalized error tends to zero on it.

The proof uses an actual short-interval distribution theorem. A global Erdős–Kac law would only determine the average of the central terms and would not on its own give the concentration used here. The two separate asymptotics for the missing and extra counts are immediate from the argument. This note makes no claim of priority for them. The question whether there are infinitely many barriers $g(n)=1$ concerns exceptional centers and is unaffected by the density-one argument.
