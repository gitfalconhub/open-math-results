# Power neighborhoods in Erdős problem 647

Write τ(m) for the number of positive divisors of m. Call n a candidate if n>24 and τ(n−k)≤k+2 for every 1≤k<n. The following statements concern hypothetical candidates.

1. **Twelfth powers.** For every candidate n and every integer t, |n−t¹²|≥2080. This is a uniform exclusion for all sizes of t. We do not know whether the bound is sharp.
2. **Cubes.** If n=t³+r and |r|≤90, the only offsets left are −64, −27, −8, −1, 27 and 64. Under Schinzel’s Hypothesis H, for every such offset and every fixed K, infinitely many positive t satisfy all the divisor inequalities with 1≤k≤K. This conditional statement draws a precise distinction between a fixed window and the original problem.
3. **A general construction.** The same conditional conclusion holds for n=t³−a³ and every integer a outside {−2,−1,0}. In each of the three exceptional families there are unconditionally no candidates.

The finite verifications use only Python’s standard library. Run `python3 verify_power_obstructions.py` in this directory. The proof below supplies the implications beyond those finite calculations. It has not been formally checked in Lean.

## The existing modular restriction

A December 1 project contribution gives M=360360 as a necessary divisor of n. We recomputed it. For any divisor d≤312 of 720720, and any k≥1 with 2τ(d)>k+2, the class n≡k modulo d fails above 97821. In fact d divides m=n−k and m>d². For each e dividing d, the numbers e and m/e give two distinct groups of divisors of m. Marking all such classes modulo 720720 leaves 0 and 360360. A direct sieve through 97821 finds that the largest n satisfying all inequalities is 24. Thus M divides every candidate. The cutoff inequalities and both finite enumerations are checked in the script. [Current project brief](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt)

## Proof of the twelfth-power exclusion

For r=n−t¹², the congruence t¹²≡−r holds modulo each of 8, 9, 5, 7, 11 and 13, whose product is M. Computing the power residues separately and intersecting the allowed offsets in [−2079,2079] leaves −2016, −1, 0, 2015 and 2079. The script independently reproduces that intersection by direct enumeration modulo M.

* **r=0.** Write n=u³ with u≥3. At k=1 the integer u³−1 has the four distinct divisors 1, u−1, u²+u+1 and u³−1. Its budget is three.
* **r=−1.** Write n=s²−1 with s=|t|⁶. The divisibility of n by 6 makes s odd and coprime to 3. At k=3, the factors s−2 and s+2 are coprime because their difference is 4 and both are odd. One is a multiple of 3 greater than 3, and the other is greater than 1. Their product has at least 3·2=6 divisors, above its budget of five.
* **r=−2016.** Divisibility by 3 forces 3 to divide t. At k=9 write n−9=t¹²−45²=81uv, with u=(t⁶−45)/9 and v=(t⁶+45)/9. Both u and v are greater than 1 and are nonmultiples of 3, since t⁶/9≡0 modulo 3 and 45/9=5. Consequently τ(n−9)=5τ(uv)≥15, above the budget of eleven.
* **r=2015.** Modulo 19, the possible values of t¹²+2015 are exactly 1, 2, 8, 12. Choose k equal to the residue. Each such k divides M, and 19 is coprime to k. Thus 19k divides n−k. Since n−k>(19k)², the paired-divisor argument yields at least 2τ(19k)=4τ(k)>k+2 divisors.
* **r=2079.** The same argument modulo 17 works with k in {1,4,5,6,9}. The script checks each numerical inequality against the cutoff 97821. This exhausts the offsets.

## Proof for cubes

The same residue calculation with exponent 3 leaves −64, −27, −8, −1, 0, 1, 8, 27 and 64. Offset 0 was excluded above. For r=1, n−1=t³ has at least four divisors. For r=8, n is even, so t is even. The k=8 budget gives τ(t³)≤10. Two distinct prime factors of t would give at least 4·4 divisors. Thus t=2ᵉ and 3e+1≤10 implies t≤8, contrary to n>97821. This proves the unconditional conclusion.

For the conditional conclusion, let a be an integer and K positive. Write F(T)=T³−a³, so F(a)=0. For each 1≤k≤K factor F(T)−k as a product of distinct monic irreducible integer polynomials g with exponents e(g,k). Distinct shifts cannot share a factor since their difference is a nonzero constant. Each g(a) is a nonzero integer because F(a)−k=−k.

Take L a positive common multiple of all |g(a)|. The normalized polynomials h_g(X)=g(a+LX)/|g(a)| have integer coefficients. All their nonconstant coefficients before division are multiples of L and their constant terms after division are ±1. They are primitive and irreducible because the variable substitution is invertible over the rationals. Their leading coefficients are positive. Crucially the product of all h_g(0) is ±1, so no prime divides the product for all integer X. Thus Schinzel’s Hypothesis H applies simultaneously to all of them. For arbitrarily large X all values are primes larger than K, and they are pairwise distinct after finitely many coincidences are discarded. An identity h_g=h_f would make the monic irreducibles g and f equal. For t=a+LX, this gives exactly

τ(t³−a³−k) = τ(k) · ∏ (e(g,k)+1).

Indeed ∏ |g(a)| raised to its respective multiplicity is k. For a cubic T³−b with b=a³+k, the multiplier is two if b is not a cube. It is four if b is a nonzero cube, by the linear factor and irreducible quadratic factor of T³−b. It is also four if b=0, by the multiplicity-three factor T. In the first case 2τ(k)≤k+2 always, since every proper divisor is at most k/2.

The exceptions to 4τ(k)≤k+2 are exactly
1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20 and 24.
Check k<60 directly. For k≥60 the estimate τ(k)≤2√k gives 4τ(k)≤k+2. We therefore need only determine which integers a have a larger cube b³ at a positive distance in this list. If a≥3 or a≤−4 the gap to the next cube is at least 37. The remaining six anchors can be checked directly. The only failures are a=−2,−1,0, exactly the three unconditionally excluded families. For the six surviving offsets with |r|≤90, take a with −a³=r. This proves statements 2 and 3. [Original Hypothesis H paper](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm)

The normalization works for any monic, nonconstant integer polynomial F with an integer zero a. One may apply the same test for each shift by factoring F(T)−k and comparing τ(k)∏(e+1) with k+2. Failure of this sufficient test alone does not exclude other possible constructions. For the three cubic exceptions, separate unconditional arguments supply the exclusions.

## Transfer from an AI-assisted discovery

In Nat Sothanaphan’s account of the GPT-5.2 Pro and Aristotle proof of Erdős #728, §3 rewrites a factorial divisibility condition one prime at a time. Lemmas 4–5 isolate the exceptional shift carrying a large prime power in a short window. §4 then classifies bad residues. For the final positive offsets we chose a prime p for which the image of t¹²+r modulo p lies entirely among shifts k with 4τ(k)>k+2 and k dividing M. The actual residue selects which shift fails. The certificates above give the complete lists for p=19 and 17. The earlier #647 project already used variable shifts for general sieving. Here, the polynomial image modulo a single prime supplies every shift needed for a given offset. [Sothanaphan, §§3–4](https://arxiv.org/html/2601.07421v1#S3)

## Literature and scope

* Tao and Teräväinen’s Theorem 1.1 controls Ω(n+k) by a constant times k on infinitely many strings. Remark 1.2 explicitly identifies the sharper #647 statement as outside their reach and explains the simultaneous-prime difficulty at short shifts. [Paper, Remark 1.2](https://arxiv.org/html/2512.01739v2#S1.SS2)
* Lau’s Theorem **1.3** proves the backward statement Ω(n−k)≤C log k simultaneously for 1<k<n for infinitely many n. Because τ(m)≤2^Ω(m), this gives a polynomial envelope with an unspecified exponent. #647 requires the exact bound k+2, including k=1. [Paper, introduction](https://arxiv.org/html/2604.15042v3#S1)
* Mian and Siddique kernel-check an exclusion through 10⁹. They distinguish the verified finite interval from an unproved global overlap claim. Our twelfth-power argument is uniform over t but applies only to selected offsets. [Paper](https://arxiv.org/abs/2608.17880)
* The #647 forum records Erdős’s unrestricted finite-window prediction under H. The Left to Solve notes also use H on individual square-offset families and give the modular multiple M used above. We based the cube construction on that prior work. The current problem brief, these papers and targeted searches did not identify the exact cubic classification or the radius 2079 statement. That search does not establish priority. [Erdős Problem #647](https://www.erdosproblems.com/647) · [Left to Solve brief](https://lefttosolve.com/p/Erdos647.erdos_647/agent.txt)

For every K, the conditional proof permits a different t. It gives neither a full solution nor an algorithm to find one. To rule out every remaining cube by an argument consistent with H, a failing shift would have to grow without bound along some sequence of bases.
