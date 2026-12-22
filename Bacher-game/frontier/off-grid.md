# The complete third-heap test for the pair {6,20}

Take Roland Bacher's [subtractive Euclidean game](https://mathoverflow.net/questions/401753). Let $G_k(n)$ say that every nonempty subset of $\{3k,10k,n\}$ is losing. Each test is an individual extension.

On the aligned grid $n=kx$, the criterion at $x>10$ is $x\bmod 60\in\{0,18,40,58\}$ by the [anchor-three theorem](odd-good.md). At scale $k=2$ this gives period 120 over the even candidates. That period fails on the odd candidates.

**Theorem.** For every $n\ge42$, $G_2(n)$ holds precisely at the following residues modulo 240.

$$
0,27,36,51,63,80,89,99,116,120,147,156,169,171,183,200,219,236.
$$

In particular $169+240j$ passes and $289+240j$ fails for every integer $j\ge0$. The least positive eventual period is 240. The earliest possible start of any positive period is 42.

## Proof

Write $P$ for a losing position, retaining repeated heaps. On odd candidates put $n=2q+1$. Let $V_{a,b}(q)=P(2a,2b,n)$ and $D_b(q)=P(2b,n)$. The three remaining tests are $V_{3,10},D_3,D_{10}$, since the seed passes and singletons lose.

For $q\ge b$ the outsider exceeds both fixed heaps. The three available moves give

$$
V_{a,b}(q)=\neg(C(q)\lor V_{a,b}(q-a)\lor V_{a,b}(q-b)).
$$

Here $C(q)$ is the preceding row in the table, or $D_1(q)$ for its first row. In the first row the two identical moves are redundant. The pair rule is $D_b(q)=\neg D_b(q-b)$ for $q\ge b$.

| $(a,b)$ | Start $s$ | True $q<s$ | Period $p$ | True residues of $q$ modulo $p$ from $s$ |
|---|---:|---|---:|---|
| 1,1 | 0 | none | 2 | 1 |
| 1,2 | 0 | none | 4 | 0 |
| 1,3 | 0 | none | 4 | 2 |
| 3,4 | 12 | 0,5,7 | 8 | 3,4,5 |
| 3,7 | 5 | 2,4 | 8 | 0,2,6 |
| 3,10 | 38 | 0,5,7,9,11,13,20,25,27,29,31,33 | 40 | 4,5,9,11,13,17,25,29,31,33,37 |

The true pair residues are $0$ modulo 2 for $D_1$, $0,1,2$ modulo 6 for $D_3$, and $0,2,4,5,7,9,11,13,16,18$ modulo 20 for $D_{10}$. Direct moves give the values at $0\le q<b$. The displayed triple rows satisfy the recurrence for $b\le q<88$. This suffices since from $q=48$ onward the proposed values and their lagged arguments repeat after 40 in the triple recurrences. The pair recurrence verifies the pair residues separately. Induction along the rows, then in $q$, proves the table. Taking the conjunction at $q\ge21$ gives
$$q\bmod120\in\{13,25,31,44,49,73,84,85,91,109\}.$$
Combining with the even rule gives the stated result.

Write $S$ for the 18 admissible residues. A period $p$ must carry both 0 and 169 into $S$ on a sufficiently late cycle. Among $i\in S$ only $i=0$ satisfies $169+i\bmod240\in S$ with the addition taken modulo 240. Thus $240\mid p$. The candidate 41 passes while $41+240j$ fails for every $j\ge1$, establishing the start.

## Verification and credits

The local Lean certificate uses the existing anchor-three examples and their project dependencies. Compile OffSeeds, OffRows and OffExact in that order with the pinned toolchain, parent search path and this folder on LEAN_PATH. The generated code carries strategy witnesses for the initial values. The induction checks a slightly longer common window to simplify the proof. Only the three files above are required in addition to their imports.

The standalone Python check uses a different proof by repeated full states. Run **python3 -B check_grid.py** with assertions enabled. Run `python3 -B gen_off.py | cmp - OffSeeds.lean` to compare the seed proof to the generated text. No third-party Python packages are needed.

For the recurrence see [Yuanhongde Wang's answer](https://mathoverflow.net/questions/401753), [Toolbloxindex's proof for a fixed core](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and [Ho2ru's notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753). The aligned anchor-three calculation is the project's earlier result. This concerns periods of individual admissions only and makes no priority claim.

[OffSeeds](OffSeeds.lean), [OffRows](OffRows.lean) and [OffExact](OffExact.lean) prove the stated results. For all scales and arbitrary new heaps see the [optimal multiplier](sharp-grid.md).
