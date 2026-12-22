# Exact extension rules through 16

The [classification](sixteen.md) counts how many additions are possible. Here we determine **exactly which positive integers work**. The [table](patterns.txt) gives the full answer for every good starting set contained in $1,\ldots,16$, including the empty set. The added number has no upper bound.

For a good starting set $S$, write $f_S(n)=1$ when $n$ is positive, is absent from $S$, and adjoining it keeps every nonempty finite subset losing for the first player. Otherwise write $f_S(n)=0$. If $S$ already fails, all answers are zero.

## A common shift, with sharp bounds

For **every** starting set contained in $1,\ldots,16$,

$$
 f_S(n)=f_S(n+2882880)\qquad(n\ge609).
$$

More precisely, for positive $a,p$ the equality $f_S(n)=f_S(n+p)$ holds simultaneously for all these sets and all $n\ge a$ **if and only if** $a\ge609$ and $2882880\mid p$. Choosing a larger shift cannot make the common threshold smaller. The same result for each smaller starting interval is below.

| Largest allowed starting number | Earliest common threshold | Least common period |
| ---: | ---: | ---: |
| 1 | 1 | 2 |
| 2 | 1 | 4 |
| 3 | 1 | 12 |
| 4 | 1 | 24 |
| 5 or 6 | 14 | 120 |
| 7 | 14 | 840 |
| 8 | 14 | 1,680 |
| 9 | 60 | 5,040 |
| 10 | 65 | 5,040 |
| 11 or 12 | 65 | 221,760 |
| 13 through 15 | 86 | 2,882,880 |
| 16 | 609 | 2,882,880 |

For instance, with $S=\{1,2,4,8,16\}$ the individual period is 6720. At $608$ the addition fails, but $608+6720=7328$ works. The last exception forces the threshold 609. At $609$ both that addition and its translate fail.

## Look up a starting set

The file [patterns.txt](patterns.txt) has one JSON object per line. The entries in `seed` are in increasing order. Use `early` when $n$ is at least one and strictly below `start`. At and above `start`, reduce $n$ modulo `period` and check membership in `residues`. A missing starting set within the range already fails the game test.

The optional [Python lookup](lookup16.py) uses the adjacent table file. From this directory try

```sh
python3 lookup16.py 1 2 4 8 16 --add 32 64 608 7328
python3 lookup16.py 3 12 16
python3 lookup16.py --scale 2 6 24 32 --add 128 192 194
```

Each query tests the proposed numbers separately. The second example reports exactly 64 and 96. In the third, only additions divisible by two are considered.

## What survives scaling

For any positive $d$, multiply the entire starting set and the proposed addition by $d$. The moves give exactly the same outcome. The optimality theorem therefore holds for **every common scale**, with the threshold and period in the table measured in units of $d$.

This gives a necessary test inside arbitrary good sets. Suppose $S$ contains $dT$ for one of the listed starting sets $T$. If $dn$ belongs to $S$ and $n$ is positive and absent from $T$, then $n$ must pass the row for $T$. No restriction is imposed on other members before using this implication. Other residue classes require separate arguments, as [the fourfold example](scales.md) illustrates.

## Why the rule works forever

The proof tests every subset of the starting set, including the empty subset. For each sublist, a finite array records the outcomes of adjoining a variable pile. After the variable pile exceeds 16, any subtraction from it moves at most 16 columns back. All other moves decrease the sum of the fixed piles. Each row is checked against the legal moves, including at small values and at ties. A simultaneous repeat of the last 16 columns allows every later column to be reduced to an earlier one. [StrideProof](StrideProof.lean) proves that step for arbitrary bounds and strides.

The internal calculation can have a longer period than the final answer. The verifier checks the proposed answer on the full stored window. It also checks that the internal period is divisible by the claimed output period. This proves the answer for every index, including proposed numbers smaller than or equal to a starting number.

To prove minimality, every nonzero rotation of the repeating word must change at least one bit. If another eventual period existed, its shift modulo the proposed period would preserve every bit. Hence the proposed period divides every eventual period. If the threshold exceeds one, the indicator immediately before it must differ from its translate by the proposed period. Any earlier periodicity would carry that discrepancy into the periodic part, a contradiction. Finally, take the maximum of the individual thresholds and the least common multiple of the periods.

## Verification

* [PatternMinimum](PatternMinimum.lean) and [PatternLink](PatternLink.lean) prove the general minimality and game arguments with standard Lean axioms.
* [PatternData](PatternData.lean) stores the bit masks. [PatternTable](PatternTable.lean) checks the full list and the certificates. [PatternExact](PatternExact.lean) states the exact result for arbitrary sets in the range.
* [PatternUniform](PatternUniform.lean) proves the common threshold and period theorem, including necessity for every positive competing pair. [PatternScale](PatternScale.lean) proves the scaling and the necessary test.
* [make_patterns.py](make_patterns.py) recreates the plain table and the bit masks using [cycles16.py](cycles16.py). The Lean verifier independently reconstructs the game outcomes. The plain file and Python lookup are conveniences outside the Lean kernel. We compared every mask in the two representations. Three additional finite checks use `native_decide`. See the [replay guide](README.md) and [axiom reports](axioms.txt).

This AI-assisted result by gitfalconhub uses [Yuanhongde Wang's fixed-seed periodicity](https://mathoverflow.net/a/518491) and the fixed-pile recurrence discussed by Toolbloxindex on [Left to Solve](https://lefttosolve.com/api/desk/board?problem=mo-401753). Wang previously reported 113 residue classes modulo 6720 for the five powers of two. The table reproduces that case. The formal game conventions follow Sudharsan Rajendiran. No priority claim is made. Individual choices still need not work together. The infinite-set question remains open here.
