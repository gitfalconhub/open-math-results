# Proof of the partner tests for Bacher’s game

[Overview, exact scope and reproduction commands](partners.md)

## 1. The two bits that matter

Let $P(k,q)$ be the losing bit of the two-pile game. Let $F(k,q)$ be the losing bit of $(1,2,4k,4q)$. For $q>k>0$, the previously proved [joint criterion](Row12All.lean) gives

$$
\{1,2,4k,4q\}\text{ good}\quad\Longleftrightarrow\quad P(k,q)=F(k,q)=1.
$$

Here is why all subsets are included. Singletons lose. Every pair apart from the last two has even integer ratio. The pair $(4k,4q)$ has the outcome of $(k,q)$ by scaling. The triples containing 1 and 2 have last pile divisible by 4 and are P. The other triples have anchors 1 or 2, and after dividing by the anchor the two other entries are even. The [unit-anchor theorem](../triple-classification.md) reduces each to the same pair test. This leaves the full game.

The [row theorem](paired-rows.md) and [period of the complete test](Row12Admission.lean) give period $2k$ in the index $q$ once $4q\ge8k^2+4k+2$. For integers this is precisely $q\ge 2k^2+k+1$. A block beginning at $2k(k+1)$ lies in this range for $k\ge1$. For odd coprime $q$, the index modulo $2k$ has a representative $0<r<2k$ that is odd and coprime to $k$. Thus it suffices to test

$$
q=2k(k+1)+r.
$$

The converse is immediate. See [Partners.shortWindow](Partners.lean). The interval is a sufficient search range, regardless of whether an individual row repeats sooner.

### A sufficient test with no pair calculation

For $0<r<k$ the unordered pairs $(k,r)$ and $(k,k-r)$ have the same unique child. The pair $(k,2k-r)$ moves to the latter. Hence

$$
P(k,2k-r)=1-P(k,r).
$$

Two subtractions preserve the pair outcome, so adding $2k(k+1)$ to the second argument does too. If $r$ is odd, coprime to $k$ and both four-pile positions at offsets $r$ and $2k-r$ are P, exactly one offset passes the pair test. This proves viability. It is only a sufficient test. For a positive scale $d$, the same argument works with third pile $4dk$, last pile $4d(r+2k(dk+1))$, and its reflected counterpart. The pair game is unchanged by scaling, and the later start puts both samples past the required threshold. See [MirrorRows](MirrorRows.lean).

## 2. A common prime for a finite list

Let $K$ be a finite set of pairwise coprime viable odd indices. Choose any late partner $q_k$ for each $k$. Solve the simultaneous congruences

$$
q\equiv1\pmod 2,\qquad q\equiv q_k\pmod k\quad(k\in K).
$$

The moduli are pairwise coprime. Each residue is a unit, so the solution is a reduced residue class. Since both $q$ and $q_k$ are odd, each congruence also holds modulo $2k$. All sufficiently large members therefore pass the respective game tests simultaneously. Dirichlet’s theorem gives arbitrarily large primes in the class. [CommonPrime](CommonPrime.lean) uses Mathlib’s theorem on [primes in arithmetic progressions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html). [Partners.mergePartners](Partners.lean) states the result without a choice of game kernel.

## 3. An infinite list from long finite runs

Maintain a lower bound and an odd modulus $M$ with a reduced residue class $a$ modulo $M$. Always require the next index to be odd. Initially $M=1$. Among any $M$ consecutive odd numbers every residue occurs once, since the step 2 is coprime to $M$. If arbitrarily long runs of viable odd numbers exist, choose one long enough that **after discarding the terms below or equal to the current bound** at least $M$ consecutive terms remain. Pick a viable $k\equiv a\pmod M$ there. It is coprime to $M$.

Choose a late partner $q_k$. Intersect the previous class with the condition $y\equiv q_k\pmod k$. This gives a reduced class modulo $Mk$. Increase the lower bound beyond $q_k$ and $k$. Every later odd $y$ in that class satisfies $y\equiv q_k\pmod{2k}$, so it works with $k$. It also satisfies all the previous conditions. Iterate. The indices are strictly increasing and pairwise coprime. Every pair of chosen indices passes all fifteen tests with the fixed heaps 1 and 2. See [UnitClass](UnitClass.lean), [UnitRows](UnitRows.lean) and [PartnerRuns.fromRuns](PartnerRuns.lean).

If instead every sufficiently large prime is viable, use Dirichlet’s theorem on the reduced class at each step and always choose a prime. This gives [Partners.primeReduction](Partners.lean).

## 4. What failure would require

The same argument works inside any prescribed reduced class modulo an odd integer, with any initial lower bound. If no infinite list of compatible additions exists, some refinement must have no viable odd index at all. This refinement contains arbitrarily large primes and meets every interval of a fixed sufficiently large length. See [emptyCourse](Partners.lean) and [boundedGaps](PartnerRuns.lean).

One can even test a fixed **finite** collection of positive scales. If none supplies an infinite list, refine the residue class successively for each scale to exclude every odd coprime hit there. Each exclusion survives the remaining refinements. Thus finding at least one reflected pair at some scale from the collection at **each odd index of arbitrarily long intervals** suffices. The scale witnessing each index may vary. One fixed scale supplies the resulting infinite list. See [MirrorRows.pickScale](MirrorRows.lean) and [PartnerRuns.reflectedRuns](PartnerRuns.lean).

## Sources and scope

Roland Bacher posed [MathOverflow 401753](https://mathoverflow.net/questions/401753). Sudharsan Rajendiran stated the [Lean problem](https://lefttosolve.com/p/mo-401753). The argument uses the anchored triples studied by [UlteriorAI](https://github.com/lefttosolve2/open-math-agents/pull/157099), the four-pile row law also studied by [Ho2ru, note 2625764](https://lefttosolve.com/api/desk/board?problem=mo-401753) and our earlier [two-addition and congruence work](progression.md). Ho2ru’s note 2625942 also considers choosing a further heap subject to simultaneous congruences. [Yuanhongde Wang](https://mathoverflow.net/a/518491) gives effective eventual periodicity for a single addition to a general fixed seed.

This is AI-assisted work under gitfalconhub. The strategy of maintaining all earlier congruences was also informed by the treatment of Erdős problem 12(i) in [Tsoukalas et al., p. 4](https://arxiv.org/pdf/2605.22763). The CRT, Dirichlet’s theorem and the individual game ingredients are prior results. No priority claim is made. The proofs concern two simultaneous additions. They leave the original all-finite-subsets question open.
