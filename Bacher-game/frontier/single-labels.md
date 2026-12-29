# An upper bound from one ordinary bit per column

In [Bacher's game](https://mathoverflow.net/questions/401753), $P(a,b)$ means that the four piles $1,2,a,b$ lose for the player to move. Write $E_i(j)=P(2i,2j)$, $H_i(j)=P(2i,2j+1)$ and $D_i(j)=P(2i+1,2j+1)$. The number of changes on a word $w$ from site $a$ through site $a+n$ is $V(w;a,n)=\sum_{s=a}^{a+n-1}[w(s)\ne w(s+1)]$. The word of interest is

$
w(s)=W_T^k(s)=E_{2k}(4kT+2s).
$

We prove **$V(w;a,n)\le n-r$** for a count $r$ computed from the preceding paired row, with every earlier answer of the target row hidden. The calculation propagates constants, copies and complements. It can certify an unchanging edge somewhere in a segment even when both endpoint values are unknown. It needs one label per live column. We give the rules, the optimality statement for this specific way of counting, and the link to [two short tests](eleven-thirtieths.md). The estimate can still be trivial for some inputs. An asymptotic numerical bound remains open.

## Eliminate the mixed bit

For $i\ge4$ define

$
Z_j=D_{i-1}(j)\lor H_{i-1}(j),\qquad
G_j=[\lfloor j/i\rfloor\text{ odd}]\land\neg Z_j,\qquad
A_j=\neg E_{i-1}(j)\land(G_{j-1}\Rightarrow G_{j-2}).
$

Put $d_j=2$ if $G_{j-1}$ holds and $d_j=1$ otherwise. For $j\ge 2i+3$ the following is an **exact rule**.

$
E_i(j)=A_j\land\neg E_i(j-i)\land\neg E_i(j-d_j).
$

Start from the [paired equations](paired-rows.md). If $G_{j-1}=0$, the mixed answer there is zero. If $G_{j-1}=1$, then $E_i(j-1)$ and $H_i(j-1)$ are both zero exactly when $H_i(j-2)=1$. This requires $G_{j-2}=1$. When both gates are on, $Z_{j-3}=1$ by the [no-three-zeros lemma](StitchInput.lean). Thus $H_i(j-3)=0$, giving $H_i(j-2)=1-E_i(j-2)$. This proves the rule, including the case where just the nearer gate is on and $A_j=0$. [BitScanRule](BitScanRule.lean) gives both the abstract and game statements.

## Propagate labels from a cut

Take $i=2k$. Give every column before $\max(b,2i+3)$ its own unknown $X_j$, where $b$ is an arbitrary cutoff. Beyond this point read $x$ at $j-i$ and $y$ at $j-d_j$. A label is a constant or a variable with a possible negation. When $A_j=0$, write 0. Otherwise simplify $\neg x\land\neg y$ as follows.

* An input 1 gives 0. An input 0 gives the complement of the other input.
* Equal labels give their complement. Opposite labels give 0.
* In every remaining case give column $j$ its own unknown $X_j$.

Interpret each $X_j$ as the actual $E_i(j)$. Induction on $j$ proves all labels correct under this one interpretation. The labels themselves use only $E_{i-1}$ and $Z$. [BitScanTags](BitScanTags.lean) checks simplification. [BitScanLabel](BitScanLabel.lean) proves correctness and independence of the target answers. In Lean, root 0 denotes the constant false, and root $j+1$ denotes $X_j$. A Boolean flag applies the optional negation.

There is a useful refinement property. If $b\le c$, replace each variable in the prediction from $c$ by its label from $b$. This gives exactly the prediction from $b$. Every resolved simplification survives this substitution. When simplification had stopped with a fresh variable at $j$, the replacement is precisely the earlier prediction at $j$. See [BitScanSubst](BitScanSubst.lean) and [BitScanRefine](BitScanRefine.lean).

## Count unavoidable equalities

At site $s$ take the label of column $4kT+2s$. Negate it at odd $s$ and leave it unchanged at even $s$. Call these the phase labels. A perfectly alternating run has constant phase.

Two sites with the same root and **opposite phase flags** therefore force at least one edge between them to have equal answers. Call this a conflict. Disjoint edge intervals with conflicting endpoints give distinct savings. Sharing a vertex is allowed. [BitScanPhase](BitScanPhase.lean) verifies this count.

Start at $a$. Read the phase labels in order and retain one flag for each root seen since the last restart. At the first conflicting site $y$, count one saving, discard the earlier flags, and restart **at $y$ itself**. Stop after reading $a+n$. Let $r$ be the number of savings.

The count is the **maximum number of conflicts with disjoint edge intervals**. Indeed, each restart picked such an interval. Conversely place a cut on the edge just before each restart. Every conflict crosses at least one cut, since within the portions separated by cuts no root has both flags. A disjoint collection can use each cut only once. [BitScanPacking](BitScanPacking.lean) gives the two bounds using integer prices. The result need not be optimal among all ways of exploiting the original game equations.

[BitScanGame](BitScanGame.lean) proves `gameBound` and the monotonicity theorem `Scan.improves`. Moving the cutoff earlier can only increase the number of certified savings. Substitution preserves every existing conflict, even when it replaces an unknown by a constant. With an array indexed by column and direct lookup by root, a single propagation and scan require linear work in the number of processed columns and sampled sites. The reference code uses an ordered map for the final scan.

## Application to the infinite pair question

Let $\mathcal F$ ask for a strictly increasing infinite sequence above 2 such that adjoining any two of its terms to 1 and 2 makes all fifteen nonempty subsets losing. The [previous lower bounds](eleven-thirtieths.md) mean that it suffices to find any one of the following certificates at a time $T\ge \lfloor p/3\rfloor-1$ for every sufficiently large prime $p\equiv359\bmod360$, taking $k=p$.

| Sites | Savings sufficient | Upper bound then obtained |
|---|---:|---:|
| 51 through 71 | 13 | 7 |
| 71 through 91 | 13 | 7 |
| 51 through 91 | 25 | 15 |

The reading, choice of test and cutoff may vary. `BitScan.shortTest` permits translation by a multiple of 120 inside a common fixed prefix.

There is a second certificate. Under failure of $\mathcal F$, within any prescribed prefix $2\le s\le N$ the [selected rows](ExtraCount.lean) must agree with $[s\text{ even}]$ at each of the following readings, where $q=\lfloor k/3\rfloor$.

* Every $T\ge q+1$.
* $T=q$ when $s$ is odd, or $s\ge6$ is divisible by four.
* $T\ge q-1$ when $s\ge19$ and $s\equiv3\bmod4$.

All such phase labels must be true, even with different cutoffs. Include the constant true in the requirements. Opposite labels anywhere in the requirements contradict them. A contradiction for every sufficiently large prime in the same class suffices for $\mathcal F$, by [collisionTest](BitScanDemand.lean). Conversely absence of opposite labels permits an assignment for these literal requirements alone. It gives no guarantee of a game realization. [BitScanDemandBound](BitScanDemandBound.lean) allows imposing any subset of the required signs before counting conflicts on a different sample. Its `limited` theorem places an upper limit of twelve savings in either indicated twenty-edge interval under the aligned-row hypotheses.

## Verification and limitations

Run [replay.sh](replay.sh) for the Lean proofs. The [axiom report](single-axioms.txt) covers 37 theorems. The following computations are separate from the universal proofs.

For $5\le k\le719$, [check_single.cpp](check_single.cpp) takes $T=1+\lceil k/3\rceil$ and processes all columns from $2i+3$ through the last sampled column. At each column it checks the scalar equation and the label against answers computed directly from the legal moves. There were 166,402,744 column checks. The rule selected the two-column input with $A_j=1$ on 898,061 occasions. In 89,213 of them using the adjacent bit in place of the two-column bit would give the wrong answer.

On all 715 full intervals from site 1 through $k-1$, the actual counts summed to 24,182. The upper estimates summed to 24,292. Ignoring repeated unknowns during the final scan, while retaining the constants, gave 24,301. Keeping common roots improved five rows, including $k=44$ where the two estimates were 9 and 13 with 6 actual changes. The signed bound was exact on 679 rows. The last discrepancy in this sample was at $k=67$.

All 1,884 estimates for the three short tests with $92\le k\le719$ were exact. The largest count for the combined interval was 14. **The combined bound of 15 does not extend to all rows.** The two-half alternative matters.

[check_paired_sites.cpp](check_paired_sites.cpp) computes the three paired bits from the [initial triangle](HeapTriangle.lean) and subsequent paired equations. It uses the reflected mixed input up to the diagonal $j=2i$. On the main diagonal $E_i(i)$ requires $i$ odd and $E_{i-1}(i)=0$, since deleting an equal pile leaves $(1,2,2i)$, losing exactly for $4\mid2i$. For $H_i(i)$ use the mixed rule with $H_i(i-1)=0$. The diagonal $D_i(i)$ excludes $D_{i-1}(i)$ and $H_i(i)$. The initial row is $E_1(j)=D_1(j)=[j\text{ odd}]$, $H_1(j)=0$.

This second calculation agreed with [the direct move table](history_check.cpp) on all 1,547,914 terminal bits for $5\le k\le1760$. For each of the readings $\lfloor k/3\rfloor-1$ and $1+\lceil k/3\rceil$ there were 12,446 full forty-edge windows starting at $51+120h$ with $h\ge0$ and ending strictly before $k$. Below are the two exceptions to a combined bound of 15 and an example attaining a smaller-half count of seven. These three rows gave the displayed split at both readings.

| $k$ | Start | First 20 | Next 20 |
|---:|---:|---:|---:|
| 1,008 | 171 | 13 | 3 |
| 1,020 | 51 | 18 | 1 |
| 888 | 171 | 7 | 8 |

Every window tested here had one half with at most seven changes. None of these three examples is a prime in the required residue class. Neither this observation nor the comparison of estimates proves an eventual bound.

Run these commands in the frontier directory with assertions enabled. [audit_single.py](audit_single.py) checks the two direct tables against one another, the examples and the totals. The C++ programs report extra partial-history experiments as well. The numbers above for the signed bound use only the lines with history parameter $-1$.

```sh
c++ -O3 -std=c++17 check_single.cpp -o check_single
c++ -O3 -std=c++17 check_paired_sites.cpp -o check_paired_sites
c++ -O3 -std=c++17 history_check.cpp -o history_check
./check_single 719 > single.txt
./check_paired_sites 1760 > paired.txt
./history_check 1760 > history.txt
python3 audit_single.py single.txt paired.txt history.txt
```

Developed by gitfalconhub with Codex. Credit to Roland Bacher for the question, Sudharsan Rajendiran for the [base formalization](../lean/BacherDefs.lean), and Ho2ru and UlteriorAI as detailed in [paired rows](paired-rows.md). The comparison uses the earlier [preceding-row forecast](history.md), [three-choice computation](overlap.md) and [short tests](eleven-thirtieths.md). No priority claim is made. Both $\mathcal F$ and the infinite-set question remain open in this work.
