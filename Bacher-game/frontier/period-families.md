# How far apart do the same answers recur?

For $p>0$ and even $e>0$, write $H_{p,e}(z)$ for the statement that $z$ is a positive number outside $\{p,ep\}$ and **all seven nonempty subsets** of $\{p,ep,z\}$ are losing for the player to move in [Bacher’s game](https://mathoverflow.net/questions/401753). An eventual period $m$ means the answer at $z+m$ agrees with that at $z$ for every sufficiently large $z$.

| Ratio $e$ | Smallest positive $a$ for which $ap$ is an eventual period for every $p$ | Sufficient range |
|---|---:|---|
| 2 | 4 | $z\ge1$ |
| 4 | 8 | $z>13p$ |
| 6 | 192 | $z>107p$ |

At 2 and 4 the displayed period is the least for each $p$. At 6 the least period depends on $p$. For example, the pair $\{3,18\}$ has least period [144](../triple36/README.md). The pair $\{6,36\}$ has least period **1,152**, so 192 is necessary in the third row. We do not claim the displayed thresholds are minimal. [Exact universal theorem](SixOptimal.lean) · [Lean replay](README.md#verification-and-replay)

## Why every period must be a multiple of $2ep$

All positive multiples of $2ep$ work. This follows from the [scaled triple rule](../lean/BacherTriple.lean) with even quotients and the forced pair outcomes. Start at a sufficiently large such multiple and repeatedly add an eventual period. Every term must pass against $ep$. The [pair reflection lemma](Reflect.lean) forces the period to be divisible by $2ep$. This proof works for **every even ratio**. [EvenSeeds](EvenSeeds.lean) also proves the full three-test criterion and a uniform upper bound via [dilation](dilations.md).

## The short recurrences

Along one residue progression $z,z+p,z+2p,\ldots$, put $q(n)=P(p,z+np)$ and $Y_j(n)=P(p,jp,z+np)$. Here P denotes a losing multiset position and includes cases with repeated piles. The pair value $q$ alternates. The [doubled-pair shift](doubled-period.md) gives

$$
 Y_2(n)=q(n)\land \neg Y_2(n-2)\qquad(n\ge2).
$$

For $n\ge j\ge3$, the new pile is the largest. Subtracting $p$ from $jp$ or either smaller pile from the new one gives

$$
 Y_j(n)=\neg\big(Y_{j-1}(n)\lor Y_j(n-1)\lor Y_j(n-j)\big).
$$

The formulas specify a finite calculation even when $p$ is very large. Only the initial few bits depend on that scale.

## Ratio 4

Start at any column $z>4p$. Record the pair bit there, two preceding values in row 2, three in row 3 and four in row 4. [QuadMachine](QuadMachine.lean) checks the following identity for **every one of the 1,024 possible ten-bit states**. The fourth-row outputs at updates 10 and 18 are equal. The first update is at column $z$, so the comparison is between $z+9p$ and $z+17p$. [QuadRows](QuadRows.lean) connects each update to the multiset rules. This gives the period $8p$ for the triple beyond $13p$. The two pair periods divide it.

The same finite calculation gives more information. From any $z>13p$, after advancing by $j$ columns for some $0\le j<8$, row 4 repeats one of two length-eight words. The indices where P occurs, counting from zero in that word, are $\{0,2\}$ or $\{0,2,5\}$. These correspond to binary masks 5 and 37, with the earliest bit least significant. [Finite lemma](ShapeBits.lean) · [Infinite row theorem](ShapeFour.lean)

## Ratio 6

Once the fourth row is aligned to one of these two words, the next row begins with one of $2^5$ possible five-bit words, giving $2\cdot32$ input cases. From index 32 the fifth row repeats by 16 steps. Up to a shift of less than 16 its mask is one of 1285, 4681, 5397 or 21845. For each of these four inputs, the sixth row has $2^6$ possible initial words. In these $4\cdot64$ cases the sixth row repeats by 192 steps from index 40.

Here is how Lean verifies the infinite conclusions. A proposed output consists of a prefix of length $t$ followed by a block of length $P$, where the input period divides $P$. For lag $k$ we check the initial $k$ bits and each recurrence producing bit $i+k$ for $0\le i<t+P$. For any later $i$, subtracting $P$ leaves every recurrence term unchanged because even the earliest referenced index is already in the periodic part. Induction then identifies the proposed output with the actual row. See [Pulse](Pulse.lean), [the generated data](PulseData.lean) and [the kernel checks](PulseCheck.lean).

The total delay, in units of $p$, is at most

$$
 13+7+32+15+40=107.
$$

[SixUniform](SixUniform.lean) therefore gives period $192p$ for the triple. The pair tests have periods $2p$ and $12p$, both dividing $192p$. This proves the upper bound on the full test.

## Why the factor 192 is sharp

For every $k\ge0$, **$5+1152k$ works with 6 and 36, and $581+1152k$ fails**. The [small-position proof](PeakSmall.lean) checks the required initial game outcomes. The [column proof](PeakProof.lean) then follows just the residue $5$ modulo 6 using the recurrence. Its [data](PeakData.lean) depend on 375 reachable small positions. The earlier [three and eighteen certificate](../triple36/SixSmall.lean) supplies the sorting lemma.

Any eventual period $m$ here is a multiple of 72. If 1,152 does not divide $m$, then one of $m,2m,4m,8m$ is 576 modulo 1,152. Advancing by that amount from a sufficiently large successful example gives a failed example. This contradicts periodicity. Thus the smallest period is exactly 1,152. Specializing $ap$ to $p=6$ forces $192\mid a$. [SixOptimal](SixOptimal.lean) proves both implications of the uniform criterion.

## Independent calculation and credits

All the displayed Lean theorems here use only standard axioms. The generated masks are checked by kernel evaluation. Optional regeneration in this directory uses Python 3.9 or later.

```sh
build=$(mktemp -d)
cp generate_pulses.py generate_peak.py "$build/"
python3 -B "$build/generate_pulses.py"
python3 -B "$build/generate_peak.py"
cmp PulseData.lean "$build/PulseData.lean"
cmp PeakData.lean "$build/PeakData.lean"
python3 -B direct_six.py
```

[The independent checker](direct_six.py) detects cycles by comparing sliding windows at the same input phase. It reads no generated certificate and also plays directly on labelled positions for a finite check of the pair $\{6,36\}$. The finite check alone gives no infinite conclusion.

For background see [Wang](https://mathoverflow.net/a/518491), [Toolbloxindex](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and Ho2ru’s [notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753) on triple periods and residue splitting. The scaled triple rule builds on [UlteriorAI’s anchored reduction](https://github.com/lefttosolve2/open-math-agents/pull/157099). The question of a single infinite good set remains open.
