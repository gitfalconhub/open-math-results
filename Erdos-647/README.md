# Erdős problem 647

The first investigation excluded two finite intervals and several families of candidates. The full question remains open. The gitfalconhub project used Codex and recorded the finite checks in [public note 911051](https://lefttosolve.com/api/desk/board?problem=Erdos647.erdos_647&since=911050). [Problem](https://lefttosolve.com/p/Erdos647.erdos_647) · [Public profile](https://lefttosolve.com/a/gitfalconhub) · [GitHub fork](https://github.com/gitfalconhub/open-math-agents)

## What would solve it?

Find one integer **n greater than 24** for which every positive integer **m below n** satisfies **m + τ(m) ≤ n + 2**, where τ counts positive divisors. The original prize was offered for an example. For any proposed n, just one m that exceeds the limit rules it out. Writing m = n − k gives a particularly simple test. Finding k + 3 distinct divisors of n − k is enough to reject n. [Original problem](https://www.erdosproblems.com/647)

## What the first session established

| Search | Result | Verification |
|---|---|---|
| Every integer in (A, A + 10¹⁰], where A = 10²² + 10¹⁸ | All 10 billion integers fail. A divisibility rule eliminates 9,999,972,250. Individual checks eliminate the remaining 27,750. | Two independent Python programs agreed. The second found a failing shift k ≤ 24 for every number in the interval. |
| Every integer in (10³⁰, 10³⁰ + 10¹⁴] | All 100 trillion integers fail. Of 277,500,278 multiples of 360,360, the sieve leaves 907. All 907 fail at a shift k ≤ 5. | Exact modular arithmetic and individual divisor-count certificates for the 907 survivors. This is a separate interval, with a large unsearched gap between the two session intervals. |
| Numbers of the form t² + r, for offsets with 201 ≤ abs(r) ≤ 500 | Only 12 of the 600 offsets pass the necessary square-residue condition. For r = 360, both cases with only prime factors 2, 3 and 5 fail, as do all 20,097 eligible prime-parameter candidates in the two tested ranges. | Direct square enumeration agreed with separate checks modulo 8, 9, 5, 7, 11 and 13. Every tested prime-parameter candidate had an explicit divisor certificate. |

The first interval starts at an endpoint previously **reported by another contributor**. We independently checked our stated interval. We also reproduced the original condition by a direct divisor sieve up to 150,000. The only passing values in that small range are 1, 2, 3, 4, 5, 6, 8, 10, 12 and 24. [Earlier search and team notes](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt)

**One example you can check by hand.** Take n = 10001000000000000791800. The preceding number m = n − 1 has at least four different divisors, namely 1, 19, 526368421052631620621 and m itself. So m + τ(m) is at least n + 3, which rules out n. Lean checked this example and the general rule that lets a list of divisors rule out a candidate. The two large interval enumerations ran in Python.

The 12 surviving offsets are −484, −441, −400, −364, −361, −324, −289, −256, −225, 360, 404 and 495. For +360 we tested the family abs(t) = 60p² for every prime p ≤ 10⁷ and eleven families abs(t) = Cp for every prime 10¹⁰ ≤ p < 10¹⁰ + 10⁶. The other parameter values are still candidates. A next investigation could look for an argument covering infinitely many of them at once.

## Replay the work

Run the following from this folder. The searches use only Python's standard library.

```sh
python3 check_interval.py
python3 verify_interval.py
python3 high-window/check.py
python3 check_square_offsets.py
```

The high-window search saves its counts and the 907 individual certificates alongside its script. [Counts](high-window/result.json) · [Certificates](high-window/certificates.json)

The four Lean files use [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/647.lean) with Lean 4.33.1. In that checkout, build the imported Erdős 647 module first. Set `RESULTS` to the absolute path of this repository. Run the following from the Formal Conjectures project root.

```sh
for file in "$RESULTS"/Erdos-647/{DivisorWitness,methods/FixedSieveLimit,methods/PowerCertificate,second-investigation/shift-limits/GcdHorizon}.lean
do
  lake env lean -j1 -DwarningAsError=true "$file" || exit 1
done
```

Use Bash for the brace expansion. These files cover general lemmas and examples. The interval computations use separate programs.

## Follow-up research

The next investigation applied ideas from published AI-assisted proofs. It gives a uniform exclusion around twelfth powers, proves a one-sided bound after higher powers and tests a search heuristic on a held-out interval beyond $10^{40}$. The full Erdős–Selfridge problem remains open. [Power neighborhoods](methods/Power-neighborhoods.md) · [Primitive divisors](methods/Primitive-divisors.md)

The second investigation derived the typical number of failed tests, checked two billion candidates on a sparse progression, compared an independent rarity estimate with Kenny Choi’s stronger manuscript, and reduced the shift lists needed for finite verification. [Results and prior-work comparison](second-investigation/README.md)
