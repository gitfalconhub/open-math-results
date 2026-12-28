# When separate partners can be chosen together

A partial result for [Roland Bacher’s game](https://mathoverflow.net/questions/401753). A set is **good** when every nonempty finite subset is a loss for the player to move. Such a loss is called P. Here we keep 1 and 2 fixed and ask when any **two** numbers from a longer list can be used with them.

## A concrete result

Take the six possible third numbers **20, 28, 36, 44, 52, 68**. There are arbitrarily large primes $q$ such that every choice $x$ from this list gives a good set

$$
\{1,2,x,4q\}.
$$

One example is **$q=22{,}469$**, so the last number is **89,876**. Lean proves [the six concrete tests and primality](PrimeCase.lean) and [the unbounded conclusion](PrimeExamples.lean).

The six games use the same fourth number. The theorem tests each of the six sets separately. Even an infinite list passing the two-addition test would leave open games involving three or more additions. [The infinite-set question](https://lefttosolve.com/p/mo-401753) remains open.

[Next result](variation.md) · Counting changes in a row bounds the number of different successful residues.

## The general result

Let $k$ be a positive odd integer. Say that $q$ is a **late partner** of $k$ if all of the following hold.

* $q$ is odd and coprime to $k$.
* $q\ge 2k^2+k+1$.
* $\{1,2,4k,4q\}$ is good.

Call $k$ **viable** if it has at least one late partner. One finite interval suffices to decide this. Check the odd $r$ with $0<r<2k$ and $\gcd(r,k)=1$, using $q=2k(k+1)+r$.

| Hypothesis | Conclusion |
| --- | --- |
| A finite list of distinct pairwise coprime odd indices is viable, possibly with a different partner for each index. | They have arbitrarily large **common prime** partners. |
| Every sufficiently large prime is viable. | There is an infinite increasing sequence of primes such that any two indices $p,q$ give a good set $\{1,2,4p,4q\}$. |
| There are arbitrarily long runs of consecutive viable odd integers. | There is an infinite increasing sequence of pairwise coprime odd indices with the same two-addition property. |
| There is no infinite list of distinct additions above 2 compatible in pairs with 1 and 2. | Every reduced odd residue class contains a reduced subprogression in which all sufficiently large indices fail viability. In particular such failures have bounded gaps. |

The implications are Lean theorems. We have **no proof** that the required runs are arbitrarily long or that all sufficiently large primes are viable. The common prime in the first conclusion need not itself be viable.

## How far the evidence goes

* **Lean with finite certificates.** The seven odd indices 5 through 17 are viable. Keeping the pairwise coprime indices $5,7,9,11,13,17$ gives the six choices above. The proof for the examples uses the native evaluator for the earlier certified table and the new lookups. [PrimeExamples](PrimeExamples.lean)
* **Two independent programs.** Every odd index from 5 through 499 passed a stronger sufficient test. There are 248 such indices, including 93 primes. Both programs returned identical results on 250,500 four-pile positions in 500 rows. This is one finite run. The upper bound 499 records the scope of the check.
* **A common progression for 93 indices.** The checker combines the prime witnesses for all primes from 5 through 499 into one explicit reduced class $q\equiv a\pmod m$. Every $q$ in this class from 498,502 on passes all 93 separate tests. The [output](partner-results.txt) gives the integers $a,m$. This application relies on the two programs for its finite inputs. The [general argument](CommonPrime.lean) is formalized. The large representative $a$ need not be prime.

[Proof and sources](partners-proof.md) · [General axiom report](partner-axioms.txt) · [Numerical axiom report](partner-example-axioms.txt)

## Reproduce the results

The [frontier script](replay.sh) includes the new Lean 4.33.1 modules. From the [pinned Mathlib project](../next/README.md#replay) run the following.

```sh
lake env sh /absolute/path/to/Bacher-game/frontier/replay.sh
```

For the larger finite check, run from this directory with C++17, Python 3.9 or newer and assertions enabled. [Direct legal moves](probe_moves.cpp) and [paired rows](probe_rows.cpp) compute the same bits in different ways. [The checker](partner_check.py) requires exact agreement before looking for partners and constructing the common congruence.

```sh
tmp=$(mktemp -d)
c++ -std=c++17 -O3 probe_moves.cpp -o "$tmp/moves"
c++ -std=c++17 -O3 probe_rows.cpp -o "$tmp/rows"
"$tmp/moves" 500 > "$tmp/moves.txt"
"$tmp/rows" 500 > "$tmp/rows.txt"
python3 -B partner_check.py "$tmp/moves.txt" "$tmp/rows.txt"
```
