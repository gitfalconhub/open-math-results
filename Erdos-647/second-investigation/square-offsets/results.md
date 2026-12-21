# Erdős #647 — three exclusions and two reductions for square offsets

A candidate is an integer n>24 satisfying τ(n−k)≤k+2 for 1≤k<n. The deductions below use the earlier, independently reproduced condition W=360360 divides n. In particular a candidate has n≥360360. The finite enumerations in this note use only exact arithmetic; run `python3 certify.py`. The original question and the prior wheel are public. [Erdős #647](https://www.erdosproblems.com/647) · [Left to Solve research notes](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt)

## Two forbidden 2-adic classes

No candidate can be 8 modulo 32. Otherwise n−8=2^a u with odd u and a≥5. Its divisor budget is 10, so u=1 and a≤9, giving n≤520. No candidate can be 24 modulo 64. In that case n−24=2^a·3u with a≥6 and gcd(u,6)=1; the exponent of 3 is precisely 1 since 9 divides n. Its budget is 26, forcing u=1 and a≤12, hence n≤12312.

For n=t²+360, the earlier wheel forces 4|t. An additional factor 2 in t would give n≡8 modulo 32, so v₂(t)=2. Of the eleven previously surviving families |t|=Cp with p an additional prime, exactly five pass this necessary test: C=60,180,300,540,1500. It eliminates all p in the six families C=120,240,360,480,600,960. The earlier quadratic family |t|=60p² remains.

For either r=404 or r=−364, n=t²+r and W|n force t=2v with v odd. Both r are 20 modulo 64, so n≡24 modulo 32. The preceding lemma now forces n≡56 modulo 64, or v≡3 or 5 modulo 8. This excludes every |t|=2s² at both offsets. Moreover each of (n−4)/4, (n−8)/16 and (n−24)/96 is a prime. For example n−24 has exact 2-adic valuation 5 and exact 3-adic valuation 1. Removing 96 leaves a cofactor coprime to 6, whose divisor count is at most ⌊26/12⌋=2. The cofactor exceeds one. At shifts 4 and 8 use their exact 2-adic valuations 2 and 4.

## The remaining +360 family |t|=60p²

Here p is an additional prime outside {2,3,5,7,11,13}, so p≥17, and n=3600p⁴+360. Modulo 17 the possible n residues are 2,3,4,7,16 including p=17. Use shifts k=2,3,4,24 for the first four. In each case d=17·gcd(W,k) divides n−k and 2τ(d)>k+2. Therefore 17|n−16, equivalent to p≡1,4,13,16 modulo 17.

Since n≡56 modulo 64, n−16 has exactly three factors of 2 counted with multiplicity. Write n−16=8·17^a u with a≥1 and gcd(u,34)=1. Its budget is 18. With u=1 one would have a≤3, hence n≤39320, contradicting W|n. With u>1 the bound 4(a+1)τ(u)≤18 forces a=1 and u prime. Hence (n−16)/136 is prime.

Modulo 19 the possible n residues are 0,3,4,5,6,8,10,15,16,18 including p=19. For residues 3,4,5,6,8,10,18 choose the matching shift k and d=19·gcd(W,k). For residue 15 choose k=72: n−72=144(25p⁴+2) is divisible by 432 since p≠3, and is also divisible by 19. Its divisor count is at least 2τ(432·19)=80>74. For every shift here the complement divisor pairing applies since p≥17 (even 3600·17⁴+360−72>(432·19)²). Residue 16 would force 19|(n−16)/136; primality gives n=2600<W. Only n≡0 modulo 19 remains, i.e. p≡5 or 14 modulo 19. These two further congruences are independent of the wheel modulo W.

## A forced prime pair at −364

Put |t|=2v. From W|t²−364 we have 5∤v. The factorization n−36=4(v−10)(v+10) has positive odd coprime factors v±10, because their gcd divides 20 and neither is divisible by 5. Exactly one, say A, is divisible by 9, since 9|n−36 and 3∤20. Since n≥W, v>300. The divisor budget gives

    τ(v−10) τ(v+10) ≤ floor(38/3) = 12.

The other factor B is greater than 1, so τ(A)≤6. A cannot be a pure power of 3: the budget would imply A≤3⁵=243, while both factors exceed 290. Writing A=3^a b with 3∤b forces a=2, b prime and τ(A)=6. Thus B is prime. For some sign ε∈{−1,1} there must be primes p,q satisfying

    |t|=18p+20ε,    q=9p+20ε.

These two prime families obey additional necessary conditions, including the three prime quotients above. They do have members passing the wheel and the shift-36 test. For example |t|=675038 has p=37501 and q=337529, but n−2=2·239·401·617·3853 disqualifies this n.

## Three complete infinite-family exclusions at +495

Suppose n=t²+495. The wheel implies 3·5·11 divides t and t is odd. If 27|t, the exact 3-adic valuation of n−9=t²+486 is 5. The bound τ(n−9)≤11 would force n−9=243, contradicting n≥W. Therefore v₃(t) is 1 or 2. The shift k=495 also gives τ(t²)≤497.

1. **Every integer |t|=1815u⁴ is excluded.** Modulo 17, n belongs to {1,2,3}, including u≡0. For n≡k with k=1,2,3 respectively, d=17·gcd(k,W) divides n−k. The pairings of divisors e and (n−k)/e for e|d give 4,8,8 divisors respectively, exceeding the budgets. The two sets are disjoint because n−k>d² for |u|≥1. The case u=0 fails the wheel.
2. **Every integer |t|=1815|u|⁵ is excluded.** For u coprime to 31, n modulo 31 belongs to {1,9,18}. Taking the corresponding k and d=31·gcd(W,k) gives respectively 4,12,24 divisors, again exceeding the budgets. If 31|u≠0 then t is divisible by 3·5·11²·31⁵, and the divisor count of its square is already 3·3·5·11=495. Increasing any prime exponent increases this count past 497, since even the smallest increase is 2·495/11=90. A new prime factor also exceeds the budget. Thus |u|=31. Its n has remainder 194040 modulo W. The case u=0 fails the wheel.
3. **Every integer |t|=5445u² is excluded.** If 5∤u then (t/5)²≡1 modulo 5, so n−20=25((t/5)²+19) is divisible by 125. Since 4|n−20, the divisor d=500 divides n−20 and n−20>d². The pairings give 24 divisors, exceeding the budget 22. If 5|u≠0 then t is divisible by 3²·5³·11². This already gives divisor count 5·7·5=175 for t². A new prime outside {3,5,11} occurring in u would contribute a factor at least 5 to τ(t²), exceeding 497. Thus t is supported solely on {3,5,11}. The enumeration below rules out all such t, including the present ones.

For smooth t=3^a5^b11^c, all exponents are positive, a≤2, and b,c≤27 since 9(2e+1)≤497 for any one exponent e. Looping over these exponents with (2a+1)(2b+1)(2c+1)≤497 and W|t²+495 leaves exactly nine values. The script reports each, with a shift k and divisor d such that d|n−k, n−k>d², and 2τ(d)>k+2. These records rule out the entire smooth subfamily.

### Complete parameter reduction for +495

All candidate |t| at this offset lie in **48 coefficient/exponent patterns**. Write |t|=C times a product of powers of distinct primes outside {3,5,11}, with C=3^a5^b11^c. The fixed three factors contribute at least 27 to τ(t²). Consequently there are at most two extra primes, a single exponent is at most 8, and the only possible pairs of exponents are (1,1) and (1,2). The bounds a≤2, b,c≤27 were established above. Extra primes cannot be 2,7 or 13 by the wheel.

For C and a single exponent e, test residues x coprime to each q∈{8,9,5,7,11,13} for C²x^(2e)+495≡0 modulo q. With two primes, one exponent is 1, so this unit-residue test with e=1 is necessary. After removing the three proved infinite families, the counts are as follows. Complete coefficient lists are printed by `certify.py`.

| Extra factor | Allowed coefficient values or count |
|---|---|
| p | 33 coefficients |
| p² | 825, 1815, 2475, 20625, 219615 |
| p⁴ | 825 |
| p⁵ | 165, 495, 825 |
| p⁷ | 165 |
| pq | 165, 495, 825, 1815 |
| pq² | 165 |

For instance no prime outside {3,5,11} can occur to exponent 3, 6, or 8 in a candidate |t|. Passing the coefficient tests is necessary only. They do not assert simultaneous prime values or any genuine candidate.

## Negative squares and the limitation of fixed shifts

For every h≥6, Schinzel’s Hypothesis H implies that for each fixed K there are arbitrarily large t satisfying all K budgets with n=t²−h². This concise extension of the prior note's h=6,…,14 argument explains why chasing a fixed obstruction near these negative squares is unlikely to settle them. A proof uses the already established normalization at t=h, where n=0. At shift k, each irreducible factor has prescribed constant content, yielding τ(n−k)=2τ(k) for nonsplit shifts and 4τ(k) for split shifts under H, with a sufficiently divisible progression. The baseline 2τ(k)≤k+2 holds by divisor pairing or by τ(k)≤1+⌊k/2⌋. The only k with 4τ(k)>k+2 are 1,2,3,4,5,6,8,9,10,12,16,18,20,24; check k<60 directly, and use τ(k)≤2√k for k≥60. For h≥6 the first positive split shift is 2h+1≥13, odd and absent from the list, and the second is 4h+4≥28. Thus all the budgets in the window are compatible. The t obtained depends on K. The earlier notes treat h=3 separately and rule out h=1,2,4,5. [Prior local results](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt) · [Schinzel and Sierpiński](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm)

A separate earlier project by Eero Tölö proves the same baseline divisibility in Lean and an extensive joint sieve on unrestricted n modulo 17, 19, 23 and 29. In particular, its modulo-17 survivors already imply the obstruction used for |t|=1815u⁴ once the possible polynomial values modulo 17 are computed. Its individual lists leave residues 0,15,16 modulo 19 after applying them to 60p²; the k=72 argument above uses the specific family. The paired-divisor and small-prime sieve methods predate this note. [Tölö’s proof and attribution to Hughes, §§3.1–3.3](https://github.com/fjordmindlabs/math/blob/main/erdos647-sparse/README.md) · [Hughes’s proof chain](https://github.com/scottdhughes/erdos647-proof-chain)

The main exclusions and prime-pair reduction are unconditional. No candidate for all shifts has been found. They are stated as deductions of this investigation; the research notes and cited #647 literature do not establish historical priority.
