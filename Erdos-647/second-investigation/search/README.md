# Exact two-billion-candidate search for Erdős #647

Every member of the chosen progression fails. Let `W = 442720643463713815200`, the product of every prime up to 47, multiplied by `16·9·5`. The search covered **all 2,000,000,000** values `n = W(2t+1)` for `3141592653 ≤ t < 5141592653`. The first and last values of `n` were 2781695842116792231317553266400 and 4552578415086206205190125636000. This is a sparse set, with a fixed gap of `2W`. It lies beyond the [reported extensive GPU search](https://github.com/veljjanoski/erdos647) and outside all continuous intervals previously tested in this investigation. The choice fixes the exact exponent of 2 in `n` at 5, while each prime through 47 divides `n`. These large, smooth factors suppress small divisors of `n/k−1` at the early shifts. None of the five reported progressions of MistyDay86 can intersect this residue class, as checked by the congruence criterion `gcd(2W,A) | (W−B)` for `At+B`. Of the three rays of megapodeai, two are also incongruent and the third tested interval ends below our first `n`. No claim is made about all other sparse public searches. [Left to Solve public team notes](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt)

## Best candidate

The unique longest passing prefix consists of **11 shifts**. Its candidate was `n = 3758544832412569575997062842400` at `t = 4244826718`. For every `k` from 1 through 11, `k` divides `n` and `n/k−1` is prime. In order, the exact values of `τ(n−k)` through shift 12 are `2, 4, 4, 6, 4, 8, 4, 8, 6, 8, 4, 24`.

At `k=12`, `n−12 = 2² · 3 · 2779061 · 112704280103140640429659`, which has 24 divisors. The allowed budget is 14. The other 1,999,999,999 candidates each fail by shift 10. These are concrete data for the [open question](https://www.erdosproblems.com/647), whose condition must hold at every earlier integer.

## Exclusion and verification

1. Use shifts `K = {1,2,3,4,5,6,8,9}`. For each `k` in `K`, write `n−k=kq` with `q=n/k−1`. Every prime of `k` divides `W/k`, so `gcd(k,q)=1`. In each case `4τ(k)>k+2`.
2. Eliminate an index if `q` has a prime divisor `p≤10009`. For these values `q>10009²`, so `1,p,q/p,q` are distinct. Multiplicativity gives `τ(n−k)≥4τ(k)>k+2`. Striking the linear residue classes eliminates 1,997,549,137 indices.
3. For the surviving 2,450,863 indices, a failed Fermat congruence and a nonsquare integer square-root check prove that a selected `q` is composite and has at least four divisors. This eliminates a further 2,450,838 indices. A passed Fermat test only retains a candidate for factorization.
4. Factor every consecutive `n−k` through and including the first violation for the remaining 25 cases. Eighteen first fail at 7, six at 10 and one at 12. The factor discovery used FLINT. The independent standard-library verifier checks complete products and proves every claimed prime recursively using the Lucas criterion with complete factorizations of `p−1`. It checked 1,205 non-base prime certificates. A separate C++ sieve finds residue classes by direct evaluation of every residue, traverses different segment sizes, and checks the Fermat survivors in reverse shift order through a second Python program.

## Replay

Run in this directory. The two search replays and certificate verification use Python's standard library and a C++17 compiler. FLINT is optional and was used only to generate the included prime certificates.

```sh
python3 verify.py
python3 search.py --count 250000000 --output part1.json
python3 search.py --first 3391592653 --count 750000000 --output part2.json
python3 search.py --first 4141592653 --count 1000000000 --output part3.json
c++ -O2 -std=c++17 replay_sieve.cpp -o replay_sieve
./replay_sieve 3141592653 2000000000 | python3 replay_cofactors.py part1.json part2.json part3.json
```

To regenerate `certificates.json`, install `python-flint` in `deps` and run `python3 build_certificates.py part1.json part2.json part3.json`. The recorded generator used python-flint 0.6.0. `result.json` records the verified final counts and `independent.json` records the separate sieve replay.
