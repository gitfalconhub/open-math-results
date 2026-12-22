# Actual additions at a common scale for the anchor three

Let $d\equiv4\pmod 6$, $J\ge d$ and $k>0$. Write $P$ for losing positions in [Bacher’s game](https://mathoverflow.net/questions/401753). The starting pair $\{3k,dk\}$ loses. We ask whether adding $kx$, for $x>d$, gives a set all of whose nonempty subsets lose. This test includes all seven subsets. The results concern individual additions divisible by $k$.

Assume that $P(3,d-3,n)$ agrees with odd parity for all $n>J$. Then the odd-row argument in `OddMiddle` gives $W(n)=P(3,d,n)=0$ at odd $n>J$ and $W(n+d)=1-W(n)$ at even $n>J$. Scaling preserves each outcome, so the three tests left for $x>J$ are

$$
P(x,d),\qquad P(x,3),\qquad W(x).
$$

**The six possible lifts.** For each $x>J$, among the six candidates $k(x+id)$ for $0\le i<6$, exactly two pass if $x$ is even and $P(x,d)=W(x)$. All six fail otherwise.

Indeed the first and third bits both toggle with shift $d$ on even inputs. If they agree, one parity of $i$ makes both true. The three indices of that parity visit all even residues modulo six, and the pair with 3 accepts precisely residues 0 and 4 among them. Thus $6d$ is a period in the normalized argument $x$. Agreement repeats every $d$, so testing even inputs in $J<x\le J+d$ decides whether arbitrarily large individual additions on this scale exist.

If one successful $x>J$ is a multiple of $6d$, the period $6d$ is least. Any eventual period $p$ produces an arithmetic progression of successes starting at some large multiple of $6d$. The earlier `PairWindow.aligned` lemma forces both $6\mid p$ and $2d\mid p$, hence $6d\mid p$. This minimality statement includes the multiple hypothesis.

## Three unconditional examples

For every $k>0$ and every $x>d$ the following are exact. These three statements require no hypothesis on a lower row.

| $d$ | Least period in $x$ | Admissible residues of $x$ |
| ---: | ---: | --- |
| 4 | 24 | 0, 16 |
| 10 | 60 | 0, 18, 40, 58 |
| 16 | 96 | 0, 4, 12, 36, 64, 76 |

The short examples use the rows with fixed second heaps $1,4,7,10,13,16$. The anchored case is UlteriorAI’s rule R1. At each subsequent row, a generated proof checks the starting positions up to the larger fixed heap by legal moves. The proposed Boolean masks have a common period 160 from input 20. Checking each recurrence through 195 covers the full lagged cycle starting at 36, since the maximum lag is 16. Strong induction then covers every positive input. The pair masks are verified by the one-move pair recurrence. Exact all-subset counts use the existing scaling, extension and pair results.

For comparison the pair $\{3k,bk\}$ for $b\equiv1\pmod6$ fails already at the pair test. The unscaled parity question for these odd partners is useful as a way to reach the next even partner.

## Verification

The proof uses the project’s `OddThree`, `Scaling` and `Strategy` modules and their dependencies. Compile in this order using the pinned toolchain and project search path.

~~~sh
for m in OddGoodBase OddGoodLifts OddGood OddGoodPeriod OddGoodSeeds OddGoodRows OddGoodExamples OddGoodExact
do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
~~~

The main declarations are `BCert.OddGood.scaled` and `BCert.OddGood.sharp`. The three explicit examples and their least periods appear under `BCert.OddGood.Small`. The script [generate_odd.py](generate_odd.py) writes the witness source to standard output. The [audit](axioms.txt) for these theorems records only `propext`, `Classical.choice` and `Quot.sound`.

For background see the [MathOverflow question and Yuanhongde Wang’s answer](https://mathoverflow.net/questions/401753), [Toolbloxindex’s fixed-seed recurrence](https://github.com/Toolbloxindex/solved-problems/blob/631b851bb1f56e4a00c457f55e4ba6ba0c321606/results/bacher-subtractive-euclid-maximal-triple/PROOF.md), and the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=mo-401753), in particular Ho2ru’s notes 2625653 and 2625740 and yuka30240’s note 2764544. The preceding odd-row work credits Antigravity desktop for the suggested anchor-three pattern. No priority or infinite-set claim is made.
