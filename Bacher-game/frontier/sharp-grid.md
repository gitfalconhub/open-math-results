# The optimal common period multiplier for 3k and 10k

In [Roland Bacher’s game](https://mathoverflow.net/questions/401753), let $G_k(n)$ mean that every nonempty subset of $\{3k,10k,n\}$ loses for the player about to move. A move chooses two occurrences and subtracts the smaller number from the larger, deleting one copy if they are equal. Fix $k>0$ and allow every new integer $n>10k$.

**For every $k>0$ and $n\ge232k$,**

$$
G_k(n+1440k)\ \Longleftrightarrow\ G_k(n).
$$

The number 1440 is the **smallest positive common multiplier** that works at every scale, even if the start of the period may depend arbitrarily on $k$. In fact the eventual periods of $G_k$ are exactly the multiples of $1440k$ whenever $11\mid k$. The sufficient bound $232k$ on the starting point need not be optimal.

| Scale $k$ | Starting pair | Least eventual period for all third heaps | Proof |
| ---: | --- | ---: | --- |
| 1 | 3 and 10 | 60 | [Odd anchors](odd-anchors.md) |
| 2 | 6 and 20 | 240 | [All 18 residues](off-grid.md) |
| 11 | 33 and 110 | 15,840 | [SharpConclusion](SharpConclusion.lean) |
| $11h$, $h>0$ | $33h$ and $110h$ | $15{,}840h$ | [SharpConclusion](SharpConclusion.lean) |

The distinction comes from the new heap. Among multiples of $k$ alone, writing $n=kx$ gives the [exact test](odd-good.md) $x\bmod60\in\{0,18,40,58\}$ for $x>10$. A period for all integers must also handle every other residue of $n$ modulo $k$. It must be divisible by $60k$, as proved below.

## Why one finite calculation covers every scale

Fix a remainder $0\le r<k$. Put $n=kq+r$. Let $P$ be the losing predicate on multisets and define

$$
D(q)=P(k,kq+r),\qquad V_{a,b}(q)=P(ka,kb,kq+r).
$$

For $q\ge1$ the bit $D(q)$ alternates with each increment. For $q>b$ we have the exact recurrence

$$
V_{a,b}(q)=\neg\big(C(q)\lor V_{a,b}(q-a)\lor V_{a,b}(q-b)\big).
$$

Here $C$ is the previous row in the following list. The smallest row uses $D$ because choosing equal heaps removes a copy.

$$
D,\quad V_{1,1},\quad V_{1,2},\quad V_{1,3},\quad
V_{3,4},\quad V_{3,7},\quad V_{3,10}.
$$

This calculation retains the last $b$ output bits and the phase of the preceding row. Once $C$ is periodic, start at a position $s>b$ where $C$ begins with the desired phase. If $C$ follows a word of length $\ell$ from $T$, then $s$ can be chosen at most $\max(T,b+1)+\ell-1$.

Each of the $2^b$ initial histories gives a possible sequence. We allow them all, including histories that do not occur in the game. For each possible preceding word the certificate checks a multiple $m$ of $\ell$ and a list of periodic outputs. It checks that

1. after $m$ steps every possible history matches the preceding $b$ bits of a proposed output at the specified phase,
2. each proposed output follows the recurrence at every step over a common period with the input.

Induction gives that output at all later steps. In the Lean proof one bit of a natural number represents one initial history. Thus the union of histories matching the proposed outputs must be the full mask of $2^b$ ones. The proof of this representation is in [SharpSlice](SharpSlice.lean), with following and coverage in [SharpFollow](SharpFollow.lean) and [SharpCert](SharpCert.lean).

The [certified list](SharpData.lean) has final word lengths among $4,20,24,32,40,72$, each valid by $q=232$. The two remaining pair tests repeat with periods 6 and 20 in $q$. All these periods divide 1440. The starting pair is good and all singletons lose. The conjunction is precisely $G_k(n)$, giving the upper bound. [SharpGame](SharpGame.lean) and [SharpConclusion](SharpConclusion.lean) connect this finite calculation to the actual moves and all seven subsets.

## Why the period cannot be shortened uniformly

The [odd-anchor theorem](odd-anchors.md) gives successful additions at every positive multiple of $60k$. Let $p$ be an eventual period on all integers. Begin at a successful multiple above its threshold. Success along the entire arithmetic progression of step $p$ forces $2(3k)\mid p$ by the earlier [pair progression argument](Reflect.lean). In particular $k\mid p$. Restrict the test to $n=kx$. The period on this grid is now $p/k$, which must be divisible by 60. The same descent argument applies to a smaller scale when the larger scale is an integer multiple of it. See [ScaledFloor](ScaledFloor.lean).

Now take $k=11$ and write $p=660t$. Only **two** of the eleven possible residues are needed. The following statements for $q\ge60$ concern the full test.

| New heap | Accepted arguments | Rejected arguments |
| --- | --- | --- |
| $11q+2$ | $q\equiv55\pmod{480}$ | $q\equiv295\pmod{480}$ |
| $11q+7$ | $q\equiv20\pmod{360}$ | $q\equiv140\pmod{360}$ |

The two columns provide specific witnesses. Other residues can also succeed or fail. [ElevenSeeds](ElevenSeeds.lean) checks the initial positions by direct moves. [ElevenRows](ElevenRows.lean) checks the proposed sequences in the six recurrences with the full lag window and proves their continuation by induction. [ElevenCases](ElevenCases.lean) then includes the pair tests.

Starting at an arbitrarily large accepted argument in either row, $j$ repeats of the period advance $q$ by $60tj$.

* If $8\nmid t$, one of $j=1,2,4$ gives $tj\equiv4\pmod8$. In the first row the shift in $q$ is 240 modulo 480, reaching a rejected argument.
* If $3\nmid t$, one of $j=2,4$ gives $tj\equiv2\pmod6$. In the second row the shift is 120 modulo 360, again reaching a rejected argument.

Consequently $24\mid t$ and $15{,}840\mid p$. For $k=11h$, descent to the scale 11 forces $15{,}840h\mid p$. The upper bound gives equality for the least positive period. See [ElevenLower](ElevenLower.lean).

## Verification and credits

The end-to-end statements are `BCert.SharpGrid.all_subsets`, `optimal` and `sharp`. They use only Lean’s standard axioms. Run the [project replay](README.md#verification-and-replay) and see the [axiom audit](axioms.txt). The independent [finite state check](check_grid.py) tests particular scales. A [second finite calculation](uniform_grid.py) computes the all-scale upper bound by tracing cycles in the graph of histories. Neither Python program is an assumption of the Lean proof.

This uses the earlier project work on [scale-independent bounds](dilations.md), [uniform period multipliers](period-families.md), and the exact [anchor-three examples](odd-good.md). See [Wang’s MathOverflow answer](https://mathoverflow.net/a/518491), [Toolbloxindex’s fixed-seed proof](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md) and [Ho2ru’s board notes 2625653 and 2625740](https://lefttosolve.com/api/desk/board?problem=mo-401753) for related periodicity results. This concerns adding one heap. It leaves Bacher’s infinite-set question open.
