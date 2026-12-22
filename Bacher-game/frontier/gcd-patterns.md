# Three forms of a possible infinite solution

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), call a set of positive integers **good** if the player about to move loses from each nonempty finite subset. The following reduction starts with **any** infinite good set. The existence of one is still open.

**One can always keep an infinite subsequence of one of the following three forms.** An infinite good set in any one form would suffice. The forms describe the chosen subsequence. Different subsequences of the original set can behave differently.

1. **Divisibility chain.** Each term divides the next with even quotient. Every nonempty subset of size at most three already passes the game tests. The larger subsets still need to be checked.
2. **Common factor and coprime remainders.** Every term is $d h_i$ for a fixed $d>0$. The $h_i$ are increasing, odd, greater than one and pairwise coprime. Dividing out $d$ gives another infinite good set.
3. **Growing common factors.** The terms are $x_i=g_i h_i$, where $g_i$ divides $g_{i+1}$ and grows strictly, while the $h_i$ are odd, greater than one and pairwise coprime. For every $j>i$ one has $\gcd(x_i,x_j)=g_i$. In particular $h_i$ is coprime to $(g_j/g_i)h_j$. A prime dividing $h_i$ may also divide $g_i$.

In forms 2 and 3, choose **any** function $B$ on the positive integers before taking the subsequence. Every prime factor of $h_j$ can be required to exceed both $x_i$ and $B(x_i)$ simultaneously for every $i<j$. In form 3 we can further require $g_j>(B(x_i)+1)g_i$ for $j>i$. For example $B(t)$ can exceed the periods of every one-new-heap test for subsets of $\{1,\ldots,t\}$, since there are only finitely many such subsets.

The formal theorem [bacher_patterns_iff](GcdPatterns.lean) states an equivalence with the original question. On the right it still requires the full good-set predicate on the chosen sequence. The arithmetic conditions alone would be much easier.

## Proof

Apply [diagonal extraction and selection](limits.md) to the given infinite set. Choose increasing terms $x_i$ so that, for each $i$, every later $x_j$ has the same residue modulo $x_i$. This can be arranged by imposing a finite list of congruences at each step. Hence for fixed $i$ the gcd of $x_i$ with **any** later term is independent of the later index. Call it $g_i$ and put $h_i=x_i/g_i$.

For $i<j$, the number $g_i$ divides both $x_j$ and $x_{j+1}$ and therefore divides $g_j$. Dividing the gcd identity by $g_i$ gives the coprimality asserted in form 3 and yields a useful exact test at every multiplier $k$.

$$
x_i\mid k x_j\quad\Longleftrightarrow\quad h_i\mid k,\qquad i<j.
$$

See [GcdFrame.lean](GcdFrame.lean) for the extraction and [GcdFresh.lean](GcdFresh.lean) for the multiplier test. A residual factor $h_i=2$ is impossible even once in a good set. It would give $x_i\mid 2x_j$ for all later $j$ but $x_i\nmid x_j$, contradicting the [eventual divisibility rule](Rigidity.lean).

If infinitely many $h_i$ equal one, retain exactly such a subsequence. The multiplier test shows that each earlier term divides every later term. The two-heap test then forces an even quotient. The [even-quotient triple theorem](../lean/BacherTriple.lean) gives the three-heap assertion. For more on the remaining tests see [finite support](finite-support.md).

Otherwise discard the finitely many $h_i=1$. Since the $h_i$ are pairwise coprime, each integer $e>1$ divides at most one of them. For any fixed bound, eventually no divisor between two and that bound is possible. Thus after any finite prefix, all sufficiently late indices meet every required lower bound on prime factors at once.

The $g_i$ form a nondecreasing sequence. If eventually constant, discard the initial exceptions, impose the prime restrictions recursively, and divide the selected set by the common factor using [scaling](../next/ScaleBlock.lean). This gives form 2. If the $g_i$ are unbounded, at each step go far enough to satisfy the additional growth restrictions for every earlier term as well. This gives form 3.

## Verification and credit

Lean 4.33.1 checks [the three cases](GcdPatterns.lean) and their connection to the multiset game. The [audit](axioms.txt) records only the standard axioms for these results. The supporting files also formalize the reasoning that selects a subsequence satisfying all earlier requirements.

The game statement follows Sudharsan Rajendiran’s formulation of Bacher’s question. The proof combines the [compatible-residue approach](limits.md) with gcd stabilization. The [Left to Solve discussion](https://lefttosolve.com/api/desk/board?problem=mo-401753) includes Ho2ru’s note 2624936 and yuka30240’s note 2764475 on using limits. We make no priority claim.
