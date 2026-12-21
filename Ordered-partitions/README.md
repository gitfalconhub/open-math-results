# When normalized matching fails for ordered partitions

For every sufficiently large $n$, normalized matching fails between the levels with $k$ and $k+1$ blocks for all integers

$$
2\le k\le \frac{1-e^{-17/2}}{17/2}n \approx 0.1176231n .
$$

An ordered partition lists disjoint nonempty blocks containing all $n$ labels. To go up one level, split a block into two consecutive blocks. Normalized matching asks whether a uniform random partition at each of the two levels can be sampled jointly so that the finer one always refines the coarser one. An obstruction is a cut after exactly $s$ labels in the list of block sizes. Splitting a block preserves an existing cut. The proof finds a cut that occurs **less** often at the finer level, which precludes such a joint sampling. The value of $s$ can depend on $n$ and $k$.

For example, with 12 labels the probability of a cut after 6 is $462/2047$ with two blocks and $868/3933$ with three. This finite failure was already reported by Giovanni Rossi. His Theorem 1.1 also supplies an ordinary matching in the entire range of our theorem. His original question about the largest antichain, and his normalized matching question near the largest level at approximately $0.7213n$, remain outside the scope of this result. [Rossi’s paper, §§1, 5–6](https://arxiv.org/html/2611.34537v1#S6) · [Original MathOverflow question](https://mathoverflow.net/questions/515645)

## Scope on Left to Solve

On 21 December 2026 the [catalogue](https://lefttosolve.com/p/mo-515645) recorded [damred’s proof of the Sperner target](https://github.com/lefttosolve2/open-math-agents/pull/307385) with statement review pending. This folder concerns failure of normalized matching. It makes no claim to that proof or its platform credit.

## Prior results and scope of the check

Rossi used a renewal process to study the location of the largest level and credited Claude for help with computations and verification. Lluis Eriksson subsequently reported failure at each fixed $k\ge2$, including the two-block threshold, and uniformly up to $(1-\varepsilon)(1-\log 2)n/\log n$ for fixed $0<\varepsilon<1$, using balanced singleton witnesses. His papers also give positive results at the uppermost levels. The linear range above goes beyond the sublinear range in those versions and uses whole families with a common boundary. A targeted search on 2 December 2026 found no earlier proof of this linear range. Priority remains unconfirmed. [Rossi, §§2 and 6](https://arxiv.org/html/2611.34537v1#S2) · [Eriksson’s first preprint](https://airr.science/papers/ARR-2026-3J6F5JGA6S97J9Z0/versions/v1/) · [Eriksson’s second preprint, Theorem 4.2](https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/versions/v1/)

## Proof and verification

1. [The boundary inequality and sparse levels](ordered-partitions.md) use labelled balls assigned to bins, with an explicit control on empty bins. This covers $k\le n/(10000\log n)$ and includes an elementary proof of the exact two-block threshold.
2. [The coefficient estimate](linear-ranks.md) gives the boundary probability for a fixed linear growth rate from above and below with a common smooth first correction. That common correction is needed to compare probabilities at consecutive levels. The method is the saddle-point expansion for large powers. [Flajolet and Sedgewick, chapter VIII](https://www.cambridge.org/core/books/abs/analytic-combinatorics/saddlepoint-asymptotics/3883510D383D57B846C4E7C8F6237335)
3. [The uniform linear-range proof](uniform-ranks.md) controls the expansion as the block size grows, bounds the correction after differencing, and certifies a positive derivative over every needed parameter interval. Its rational certificate and the exact finite examples were rerun during review. The asymptotic estimates have been checked as a written mathematical argument. A machine formalization and an explicit starting value of $n$ remain open.

Run the following commands here using Python 3.9 or later. All calculations use the standard library.

```sh
python3 derivative_cert.py
python3 extend_derivative.py
python3 normalized_rank.py
python3 check_linear_examples.py
python3 prefix_hall.py 500 10 90
```

The first two commands certify 23 intervals from 9 to 101 and a further 500 from $17/2$ to 9, all with rational arithmetic. The third checks the exact two-block transition by an integer flow on the composition types. The fourth uses integer inclusion–exclusion to verify 24 illustrative probability drops, with $n$ between 90 and 900. It converts to decimal only for display. The last tests 90 pairs near the largest level for an antichain described by an increasing set of the first ten boundaries. The tested families produced no counterexample.
